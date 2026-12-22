import Mathlib.Tactic
import Mathlib.Data.Finset.Sort

namespace Odd17FromAFF14Odd8

private def IsDissoc (T : Finset ℤ) : Prop :=
  ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B

private def IsAFF (T : Finset ℤ) : Prop :=
  ∀ A ⊆ T, ∀ B ⊆ T, A.card = B.card → A.sum id = B.sum id → A = B

private def InP3 (F : Finset ℤ) (w : ℤ) : Prop :=
  ∃ u ∈ F, ∃ v ∈ F, w = F.sum id - u - v

private def R3 (K : Finset ℤ) : Finset ℤ :=
  K.image (fun u => K.sum id - u)

private def R2 (K : Finset ℤ) : Finset ℤ :=
  (K ×ˢ K).image (fun p => K.sum id - p.1 - p.2)

-- Basic helper: affine map invariance of IsAFF
private lemma isAFF_image_affine {T : Finset ℤ} {m c : ℤ} (hm : m ≠ 0) :
    IsAFF (T.image (fun x => m * x + c)) ↔ IsAFF T := by
  have hinj : Function.Injective (fun x : ℤ => m * x + c) := by
    intro x y h
    have h1 : m * x = m * y := by dsimp only at h; omega
    exact mul_left_cancel₀ hm h1
  constructor
  · intro h A hA B hB hcard hsum
    have hA' : A.image (fun x => m * x + c) ⊆ T.image (fun x => m * x + c) :=
      Finset.image_subset_image hA
    have hB' : B.image (fun x => m * x + c) ⊆ T.image (fun x => m * x + c) :=
      Finset.image_subset_image hB
    have hcard' : (A.image (fun x => m * x + c)).card = (B.image (fun x => m * x + c)).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj, hcard]
    have hsumA : (A.image (fun x => m * x + c)).sum id = m * A.sum id + (A.card : ℤ) * c := by
      rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
      simp only [id, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; rw [← Finset.mul_sum]
    have hsumB : (B.image (fun x => m * x + c)).sum id = m * B.sum id + (B.card : ℤ) * c := by
      rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
      simp only [id, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; rw [← Finset.mul_sum]
    have hsum' : (A.image (fun x => m * x + c)).sum id = (B.image (fun x => m * x + c)).sum id := by
      rw [hsumA, hsumB, hcard, hsum]
    have heq := h _ hA' _ hB' hcard' hsum'
    exact Finset.image_injective hinj heq
  · intro h A' hA' B' hB' hcard' hsum'
    rw [Finset.subset_image_iff] at hA' hB'
    rcases hA' with ⟨A, hA, rfl⟩
    rcases hB' with ⟨B, hB, rfl⟩
    have hcard : A.card = B.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj] at hcard'
      exact hcard'
    have hsumA : (A.image (fun x => m * x + c)).sum id = m * A.sum id + (A.card : ℤ) * c := by
      rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
      simp only [id, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; rw [← Finset.mul_sum]
    have hsumB : (B.image (fun x => m * x + c)).sum id = m * B.sum id + (B.card : ℤ) * c := by
      rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
      simp only [id, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; rw [← Finset.mul_sum]
    rw [hsumA, hsumB, hcard] at hsum'
    have hmul : m * A.sum id = m * B.sum id := by omega
    have hsum : A.sum id = B.sum id := mul_left_cancel₀ hm hmul
    rw [h A hA B hB hcard hsum]

-- Pointwise orientation into 1 mod 4
private def orient4 (x : ℤ) : ℤ := if x % 4 = 1 then x else -x

private lemma orient4_mod4 {x : ℤ} (hx : x % 2 = 1) : orient4 x % 4 = 1 := by
  unfold orient4
  split_ifs with h <;> omega

private lemma orient4_abs {x : ℤ} (hx : 0 < x) : |orient4 x| = x := by
  unfold orient4
  split_ifs
  · exact abs_of_pos hx
  · rw [abs_neg, abs_of_pos hx]

private lemma orient4_injOn {S : Finset ℤ} (hpos : ∀ x ∈ S, 0 < x) :
    Set.InjOn orient4 (S : Set ℤ) := by
  intro x hx y hy hxy
  have h1 := orient4_abs (hpos x hx)
  have h2 := orient4_abs (hpos y hy)
  rw [hxy] at h1
  omega

private lemma isDissoc_of_orient4 {T : Finset ℤ} (hpos : ∀ x ∈ T, 0 < x)
    (hD : IsDissoc (T.image orient4)) : IsDissoc T := by
  intro A hA B hB hsum
  let Ap := A.filter (fun x => x % 4 = 1)
  let An := A.filter (fun x => x % 4 ≠ 1)
  let Bp := B.filter (fun x => x % 4 = 1)
  let Bn := B.filter (fun x => x % 4 ≠ 1)
  have hAsplit : Ap ∪ An = A := by
    ext x; simp only [Ap, An, Finset.mem_union, Finset.mem_filter]; tauto
  have hBsplit : Bp ∪ Bn = B := by
    ext x; simp only [Bp, Bn, Finset.mem_union, Finset.mem_filter]; tauto
  have hAdisj : Disjoint Ap An := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hBdisj : Disjoint Bp Bn := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsumA : A.sum id = Ap.sum id + An.sum id := by
    rw [← hAsplit, Finset.sum_union hAdisj]
  have hsumB : B.sum id = Bp.sum id + Bn.sum id := by
    rw [← hBsplit, Finset.sum_union hBdisj]
  have hinj : Set.InjOn orient4 (T : Set ℤ) := orient4_injOn hpos
  have hAp_im : (Ap.image orient4).sum id = Ap.sum id := by
    rw [Finset.sum_image (fun x hx y hy hxy => hinj (hA (Finset.mem_of_mem_filter x hx)) (hA (Finset.mem_of_mem_filter y hy)) hxy)]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [id, orient4, if_pos (Finset.mem_filter.mp hx).2]
  have hBp_im : (Bp.image orient4).sum id = Bp.sum id := by
    rw [Finset.sum_image (fun x hx y hy hxy => hinj (hB (Finset.mem_of_mem_filter x hx)) (hB (Finset.mem_of_mem_filter y hy)) hxy)]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [id, orient4, if_pos (Finset.mem_filter.mp hx).2]
  have hAn_im : (An.image orient4).sum id = -An.sum id := by
    rw [Finset.sum_image (fun x hx y hy hxy => hinj (hA (Finset.mem_of_mem_filter x hx)) (hA (Finset.mem_of_mem_filter y hy)) hxy)]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [id, orient4, if_neg (Finset.mem_filter.mp hx).2]
  have hBn_im : (Bn.image orient4).sum id = -Bn.sum id := by
    rw [Finset.sum_image (fun x hx y hy hxy => hinj (hB (Finset.mem_of_mem_filter x hx)) (hB (Finset.mem_of_mem_filter y hy)) hxy)]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [id, orient4, if_neg (Finset.mem_filter.mp hx).2]
  have hdisj1 : Disjoint (Ap.image orient4) (Bn.image orient4) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨y, hy, hyx⟩
    have hxpos : 0 < x := hpos x (hA (Finset.mem_of_mem_filter x hx))
    have hypos : 0 < y := hpos y (hB (Finset.mem_of_mem_filter y hy))
    have hx4 : x % 4 = 1 := (Finset.mem_filter.mp hx).2
    have hy4 : y % 4 ≠ 1 := (Finset.mem_filter.mp hy).2
    simp only [orient4, if_pos hx4, if_neg hy4] at hyx
    omega
  have hdisj2 : Disjoint (Bp.image orient4) (An.image orient4) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨y, hy, hyx⟩
    have hxpos : 0 < x := hpos x (hB (Finset.mem_of_mem_filter x hx))
    have hypos : 0 < y := hpos y (hA (Finset.mem_of_mem_filter y hy))
    have hx4 : x % 4 = 1 := (Finset.mem_filter.mp hx).2
    have hy4 : y % 4 ≠ 1 := (Finset.mem_filter.mp hy).2
    simp only [orient4, if_pos hx4, if_neg hy4] at hyx
    omega
  have hsub1 : Ap.image orient4 ∪ Bn.image orient4 ⊆ T.image orient4 :=
    Finset.union_subset
      (Finset.image_subset_image (Finset.Subset.trans (Finset.filter_subset _ _) hA))
      (Finset.image_subset_image (Finset.Subset.trans (Finset.filter_subset _ _) hB))
  have hsub2 : Bp.image orient4 ∪ An.image orient4 ⊆ T.image orient4 :=
    Finset.union_subset
      (Finset.image_subset_image (Finset.Subset.trans (Finset.filter_subset _ _) hB))
      (Finset.image_subset_image (Finset.Subset.trans (Finset.filter_subset _ _) hA))
  have hsum_eq : (Ap.image orient4 ∪ Bn.image orient4).sum id =
      (Bp.image orient4 ∪ An.image orient4).sum id := by
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, hAp_im, hBn_im, hBp_im, hAn_im]
    omega
  have heq := hD _ hsub1 _ hsub2 hsum_eq
  ext x
  constructor
  · intro hx
    by_cases hx4 : x % 4 = 1
    · have hmem : orient4 x ∈ Ap.image orient4 ∪ Bn.image orient4 :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hx4⟩))
      rw [heq] at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨y, hy, hyx⟩
        have hxy : y = x := hinj (hB (Finset.mem_of_mem_filter y hy)) (hA hx) hyx
        rw [← hxy]; exact Finset.mem_of_mem_filter y hy
      · rcases Finset.mem_image.mp h2 with ⟨y, hy, hyx⟩
        have hxpos := hpos x (hA hx)
        have hypos := hpos y (hA (Finset.mem_of_mem_filter y hy))
        have hy4 := (Finset.mem_filter.mp hy).2
        simp only [orient4, if_pos hx4, if_neg hy4] at hyx
        omega
    · have hmem : orient4 x ∈ Bp.image orient4 ∪ An.image orient4 :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hx4⟩))
      rw [← heq] at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨y, hy, hyx⟩
        have hxpos := hpos x (hA hx)
        have hypos := hpos y (hA (Finset.mem_of_mem_filter y hy))
        have hy4 := (Finset.mem_filter.mp hy).2
        simp only [orient4, if_neg hx4, if_pos hy4] at hyx
        omega
      · rcases Finset.mem_image.mp h2 with ⟨y, hy, hyx⟩
        have hxy : y = x := hinj (hB (Finset.mem_of_mem_filter y hy)) (hA hx) hyx
        rw [← hxy]; exact Finset.mem_of_mem_filter y hy
  · intro hx
    by_cases hx4 : x % 4 = 1
    · have hmem : orient4 x ∈ Bp.image orient4 ∪ An.image orient4 :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hx4⟩))
      rw [← heq] at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨y, hy, hyx⟩
        have hxy : y = x := hinj (hA (Finset.mem_of_mem_filter y hy)) (hB hx) hyx
        rw [← hxy]; exact Finset.mem_of_mem_filter y hy
      · rcases Finset.mem_image.mp h2 with ⟨y, hy, hyx⟩
        have hxpos := hpos x (hB hx)
        have hypos := hpos y (hB (Finset.mem_of_mem_filter y hy))
        have hy4 := (Finset.mem_filter.mp hy).2
        simp only [orient4, if_pos hx4, if_neg hy4] at hyx
        omega
    · have hmem : orient4 x ∈ Ap.image orient4 ∪ Bn.image orient4 :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hx4⟩))
      rw [heq] at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨y, hy, hyx⟩
        have hxpos := hpos x (hB hx)
        have hypos := hpos y (hB (Finset.mem_of_mem_filter y hy))
        have hy4 := (Finset.mem_filter.mp hy).2
        simp only [orient4, if_neg hx4, if_pos hy4] at hyx
        omega
      · rcases Finset.mem_image.mp h2 with ⟨y, hy, hyx⟩
        have hxy : y = x := hinj (hA (Finset.mem_of_mem_filter y hy)) (hB hx) hyx
        rw [← hxy]; exact Finset.mem_of_mem_filter y hy

-- AFF8(Z) from positive Odd8
private lemma aff8_of_odd8
    (hOdd8 : ∀ S : Finset ℤ, S.card = 8 → (∀ x ∈ S, 0 < x ∧ x % 2 = 1) →
      ∃ T ⊆ S, T.card = 5 ∧ IsDissoc T)
    {S : Finset ℤ} (hcard : 8 ≤ S.card) :
    ∃ T ⊆ S, T.card = 5 ∧ IsAFF T := by
  rcases Finset.exists_subset_card_eq hcard with ⟨S8, hS8sub, hS8card⟩
  have hne : S8.Nonempty := Finset.card_pos.mp (by omega)
  let m := S8.min' hne
  let f : ℤ → ℤ := fun x => 2 * x + (1 - 2 * m)
  have hf_inj : Function.Injective f := by intro x y h; dsimp [f] at h; omega
  have hImCard : (S8.image f).card = 8 := by
    rw [Finset.card_image_of_injective _ hf_inj, hS8card]
  have hImPos : ∀ y ∈ S8.image f, 0 < y ∧ y % 2 = 1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hle : m ≤ x := Finset.min'_le S8 x hx
    dsimp [f]
    omega
  rcases hOdd8 (S8.image f) hImCard hImPos with ⟨T', hT'sub, hT'card, hT'diss⟩
  rw [Finset.subset_image_iff] at hT'sub
  rcases hT'sub with ⟨T, hTsub, rfl⟩
  refine ⟨T, Finset.Subset.trans hTsub hS8sub, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj] at hT'card; exact hT'card
  · have hAFF' : IsAFF (T.image f) := fun A hA B hB _ hsum => hT'diss A hA B hB hsum
    exact (isAFF_image_affine (m := 2) (c := 1 - 2 * m) (by norm_num)).mp hAFF'

-- Mod-8 sum congruence
private lemma sum_mod_eq {A : Finset ℤ} {M r : ℤ} (hM : 0 < M)
    (hA : ∀ x ∈ A, x % M = r % M) :
    A.sum id % M = ((A.card : ℤ) * r) % M := by
  induction A using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have hx' : x % M = r % M := hA x (Finset.mem_insert_self x s)
    have hs' : s.sum id % M = ((s.card : ℤ) * r) % M :=
      ih (fun y hy => hA y (Finset.mem_insert_of_mem hy))
    push_cast
    have h1 : (id x + s.sum id) % M = (x % M + s.sum id % M) % M := by
      simp only [id]; exact Int.add_emod x (s.sum id) M
    have h2 : (((s.card : ℤ) + 1) * r) % M = (r % M + ((s.card : ℤ) * r) % M) % M := by
      have : ((s.card : ℤ) + 1) * r = r + (s.card : ℤ) * r := by ring
      rw [this, Int.add_emod]
    rw [h1, h2, hx', hs']

-- Mod-8 rule: inside one odd mod-8 class, AFF => Dissoc for card <= 6
private lemma isDissoc_of_isAFF_mod8 {T : Finset ℤ} {r : ℤ}
    (hr : r % 2 = 1) (hT : ∀ x ∈ T, x % 8 = r % 8) (hcard : T.card ≤ 6)
    (hAFF : IsAFF T) : IsDissoc T := by
  intro A hA B hB hsum
  have hmodA := sum_mod_eq (M := 8) (r := r) (by norm_num) (fun x hx => hT x (hA hx))
  have hmodB := sum_mod_eq (M := 8) (r := r) (by norm_num) (fun x hx => hT x (hB hx))
  rw [hsum] at hmodA
  have hmod : ((A.card : ℤ) * r) % 8 = ((B.card : ℤ) * r) % 8 := hmodA.symm.trans hmodB
  have hAc : A.card ≤ 6 := le_trans (Finset.card_le_card hA) hcard
  have hBc : B.card ≤ 6 := le_trans (Finset.card_le_card hB) hcard
  have hrm : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
  have hmod' : ((A.card : ℤ) * (r % 8)) % 8 = ((B.card : ℤ) * (r % 8)) % 8 := by
    rw [Int.mul_emod ((A.card : ℤ)) (r % 8) 8, Int.emod_emod, ← Int.mul_emod, Int.mul_emod ((B.card : ℤ)) (r % 8) 8, Int.emod_emod, ← Int.mul_emod]; exact hmod
  have hce : A.card = B.card := by
    rcases hrm with h | h | h | h <;> rw [h] at hmod' <;> omega
  exact hAFF A hA B hB hce hsum

-- Blocker equation (1) for AFF5 F in class r and y in class r+4 (mod 8)
private lemma blocker_eq {F : Finset ℤ} {r y : ℤ}
    (hr : r % 2 = 1) (hFmod : ∀ x ∈ F, x % 8 = r % 8)
    (hFcard : F.card = 5) (hFAFF : IsAFF F)
    (hymod : y % 8 = (r + 4) % 8)
    (hnoDS : ¬ IsDissoc (insert y F)) :
    (-y = -F.sum id) ∨ InP3 F (-y) := by
  have hyNotF : y ∉ F := by
    intro hyF
    have h1 := hFmod y hyF
    omega
  have hFdiss : IsDissoc F := isDissoc_of_isAFF_mod8 hr hFmod (by omega) hFAFF
  unfold IsDissoc at hnoDS
  push_neg at hnoDS
  rcases hnoDS with ⟨A0, hA0, B0, hB0, hsum0, hne0⟩
  let A1 := A0 \ B0
  let B1 := B0 \ A0
  have hdisj1 : Disjoint A1 B1 := disjoint_sdiff_sdiff
  have hA1sub : A1 ⊆ insert y F := Finset.Subset.trans Finset.sdiff_subset hA0
  have hB1sub : B1 ⊆ insert y F := Finset.Subset.trans Finset.sdiff_subset hB0
  have hsum1 : A1.sum id = B1.sum id := by
    have hA0s : A0.sum id = A1.sum id + (A0 ∩ B0).sum id := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A0 B0), Finset.sdiff_union_inter]
    have hB0s : B0.sum id = B1.sum id + (B0 ∩ A0).sum id := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B0 A0), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at hB0s
    omega
  have hne1 : A1 ≠ B1 := by
    intro heq
    apply hne0
    ext z
    have hz := Finset.ext_iff.mp heq z
    simp only [A1, B1, Finset.mem_sdiff] at hz
    tauto
  -- y must be in A1 or B1
  have hyIn : y ∈ A1 ∨ y ∈ B1 := by
    by_contra h
    push_neg at h
    have hA1F : A1 ⊆ F := by
      intro z hz
      have := hA1sub hz
      rcases Finset.mem_insert.mp this with rfl | hzF
      · exact False.elim (h.1 hz)
      · exact hzF
    have hB1F : B1 ⊆ F := by
      intro z hz
      have := hB1sub hz
      rcases Finset.mem_insert.mp this with rfl | hzF
      · exact False.elim (h.2 hz)
      · exact hzF
    exact hne1 (hFdiss A1 hA1F B1 hB1F hsum1)
  -- WLOG y ∈ A and y ∉ B
  suffices hstep : ∀ A B : Finset ℤ,
      A ⊆ insert y F → B ⊆ insert y F → Disjoint A B →
      A.sum id = B.sum id → y ∈ A → y ∉ B →
      (-y = -F.sum id) ∨ InP3 F (-y) by
    rcases hyIn with hyA | hyB
    · exact hstep A1 B1 hA1sub hB1sub hdisj1 hsum1 hyA (Finset.disjoint_left.mp hdisj1 hyA)
    · exact hstep B1 A1 hB1sub hA1sub hdisj1.symm hsum1.symm hyB (Finset.disjoint_right.mp hdisj1 hyB)
  intro A B hA hB hdisj hsum hyA hyB
  let A' := A.erase y
  have hA'F : A' ⊆ F := by
    intro z hz
    have hzA := Finset.mem_of_mem_erase hz
    have hzne := Finset.ne_of_mem_erase hz
    rcases Finset.mem_insert.mp (hA hzA) with rfl | hzF
    · exact False.elim (hzne rfl)
    · exact hzF
  have hBF : B ⊆ F := by
    intro z hz
    rcases Finset.mem_insert.mp (hB hz) with rfl | hzF
    · exact False.elim (hyB hz)
    · exact hzF
  have hdisj' : Disjoint A' B := Disjoint.mono_left (Finset.erase_subset y A) hdisj
  have hsum' : y + A'.sum id = B.sum id := by
    have h1 := Finset.add_sum_erase A id hyA
    dsimp only [A']
    change y + (A.erase y).sum id = A.sum id at h1
    omega
  have hmodA' := sum_mod_eq (M := 8) (r := r) (by norm_num) (fun x hx => hFmod x (hA'F hx))
  have hmodB := sum_mod_eq (M := 8) (r := r) (by norm_num) (fun x hx => hFmod x (hBF hx))
  have hcard_sum : A'.card + B.card ≤ 5 := by
    rw [← Finset.card_union_of_disjoint hdisj', ← hFcard]
    exact Finset.card_le_card (Finset.union_subset hA'F hBF)
  -- Mod 8 constraint on A'.card - B.card
  have hmod_eq : (r + 4 + (A'.card : ℤ) * r) % 8 = ((B.card : ℤ) * r) % 8 := by
    have h1 : (y + A'.sum id) % 8 = B.sum id % 8 := by rw [hsum']
    rw [Int.add_emod, hymod, hmodA', hmodB] at h1
    have h2 : ((r + 4) % 8 + ((A'.card : ℤ) * r) % 8) % 8 = (r + 4 + (A'.card : ℤ) * r) % 8 := by
      rw [← Int.add_emod]
    rw [← h2]; exact h1
  have hdiv : (((A'.card : ℤ) - (B.card : ℤ) + 1) * r + 4) % 8 = 0 := by
    have hsub : ((r + 4 + (A'.card : ℤ) * r) - (B.card : ℤ) * r) % 8 = 0 := by
      rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
    have : ((A'.card : ℤ) - (B.card : ℤ) + 1) * r + 4 = (r + 4 + (A'.card : ℤ) * r) - (B.card : ℤ) * r := by ring
    rw [this]; exact hsub
  have hk : ((A'.card : ℤ) - (B.card : ℤ)) = -5 ∨ ((A'.card : ℤ) - (B.card : ℤ)) = 3 := by
    have hrm : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
    have hmul : (((A'.card : ℤ) - (B.card : ℤ) + 1) * (r % 8) + 4) % 8 = 0 := by
      rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
      exact hdiv
    rcases hrm with h | h | h | h <;> rw [h] at hmul <;> omega
  rcases hk with hk5 | hk3
  · -- A'.card = 0, B.card = 5 => B = F, A' = ∅ => -y = -F.sum id
    left
    have hA'0 : A' = ∅ := Finset.card_eq_zero.mp (by omega)
    have hBF_eq : B = F := Finset.eq_of_subset_of_card_le hBF (by omega)
    rw [hA'0, hBF_eq] at hsum'
    simp only [Finset.sum_empty, add_zero] at hsum'
    omega
  · -- A'.card - B.card = 3, A'.card + B.card <= 5 => (4,1) or (3,0)
    right
    have hcases : (A'.card = 4 ∧ B.card = 1) ∨ (A'.card = 3 ∧ B.card = 0) := by omega
    rcases hcases with ⟨hA'4, hB1⟩ | ⟨hA'3, hB0⟩
    · rcases Finset.card_eq_one.mp hB1 with ⟨u, rfl⟩
      have huF : u ∈ F := hBF (Finset.mem_singleton_self u)
      have hU : A' ∪ {u} = F := by
        apply Finset.eq_of_subset_of_card_le (Finset.union_subset hA'F hBF)
        rw [Finset.card_union_of_disjoint hdisj', hA'4, Finset.card_singleton, hFcard]
      have hFsum : F.sum id = A'.sum id + u := by
        rw [← hU, Finset.sum_union hdisj', Finset.sum_singleton]; rfl
      refine ⟨u, huF, u, huF, ?_⟩
      simp only [Finset.sum_singleton, id_eq] at hsum' hFsum ⊢
      omega
    · have hBempty : B = ∅ := Finset.card_eq_zero.mp hB0
      have hrem_card : (F \ A').card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card hA'F; omega
      rcases Finset.card_eq_two.mp hrem_card with ⟨u, v, huv, hrem_eq⟩
      have huF : u ∈ F := (Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1
      have hvF : v ∈ F := (Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1
      have hFsum : F.sum id = A'.sum id + (u + v) := by
        have h1 : (F \ A' ∪ A').sum id = F.sum id := by rw [Finset.sdiff_union_of_subset hA'F]
        rw [Finset.sum_union Finset.sdiff_disjoint, hrem_eq, Finset.sum_pair huv] at h1
        simp only [id_eq] at h1 ⊢
        omega
      rw [hBempty, Finset.sum_empty] at hsum'
      exact ⟨u, huF, v, hvF, by omega⟩

-- First varying bit normalization
private lemma first_varying_bit {X : Finset ℤ} (hcard : 2 ≤ X.card) (a : ℤ) (ha : a ∈ X) :
    ∃ (v : ℕ) (U : Finset ℤ),
      U.card = X.card ∧
      (∀ x ∈ X, (2 : ℤ) ^ v ∣ (x - a)) ∧
      X = U.image (fun u => a + (2 : ℤ) ^ v * u) ∧
      0 ∈ U ∧
      (∃ u ∈ U, u % 2 = 1) := by
  have hex : ∃ x0 ∈ X, x0 ≠ a := by
    by_contra h
    push_neg at h
    have hsub : X ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (h x hx)
    have := Finset.card_le_card hsub
    simp at this
    omega
  rcases hex with ⟨x0, hx0X, hx0ne⟩
  let N := (x0 - a).natAbs
  let D := (Finset.range (N + 1)).filter (fun d => ∀ x ∈ X, (2 : ℤ) ^ d ∣ (x - a))
  have h0D : 0 ∈ D := by
    simp only [D, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, fun x _ => by simp⟩
  let v := D.max' ⟨0, h0D⟩
  have hvD : v ∈ D := Finset.max'_mem D ⟨0, h0D⟩
  have hv_div : ∀ x ∈ X, (2 : ℤ) ^ v ∣ (x - a) := (Finset.mem_filter.mp hvD).2
  have hv_not_succ : ¬ (∀ x ∈ X, (2 : ℤ) ^ (v + 1) ∣ (x - a)) := by
    intro hall
    by_cases hle : v + 1 ≤ N
    · have hmem : v + 1 ∈ D := by
        simp only [D, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hall⟩
      have := Finset.le_max' D (v + 1) hmem
      omega
    · have hdvd := hall x0 hx0X
      have hle_abs : ((2 : ℤ) ^ (v + 1)).natAbs ≤ (x0 - a).natAbs :=
        Int.natAbs_le_of_dvd_ne_zero hdvd (by omega)
      have hpow_gt : v + 1 < 2 ^ (v + 1) := Nat.lt_two_pow_self
      have hpow_abs : ((2 : ℤ) ^ (v + 1)).natAbs = 2 ^ (v + 1) := by
        simp
      rw [hpow_abs] at hle_abs
      omega
  let U := X.image (fun x => (x - a) / (2 : ℤ) ^ v)
  have hpow_ne : (2 : ℤ) ^ v ≠ 0 := by positivity
  have hrec : ∀ x ∈ X, a + (2 : ℤ) ^ v * ((x - a) / (2 : ℤ) ^ v) = x := by
    intro x hx
    have hmul := Int.mul_ediv_cancel' (hv_div x hx)
    omega
  have hinj : Set.InjOn (fun x => (x - a) / (2 : ℤ) ^ v) (X : Set ℤ) := by
    intro x hx y hy hxy
    have h1 := hrec x hx
    have h2 := hrec y hy
    dsimp only at hxy
    rw [hxy] at h1
    omega
  refine ⟨v, U, Finset.card_image_of_injOn hinj, hv_div, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      exact Finset.mem_image.mpr ⟨(x - a) / (2 : ℤ) ^ v, Finset.mem_image_of_mem _ hx, hrec x hx⟩
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
      rw [hrec y hy]; exact hy
  · exact Finset.mem_image.mpr ⟨a, ha, by simp⟩
  · push_neg at hv_not_succ
    rcases hv_not_succ with ⟨x, hxX, hndvd⟩
    refine ⟨(x - a) / (2 : ℤ) ^ v, Finset.mem_image_of_mem _ hxX, ?_⟩
    by_contra hodd
    have hev : ((x - a) / (2 : ℤ) ^ v) % 2 = 0 := by omega
    rcases Int.dvd_of_emod_eq_zero hev with ⟨q, hq⟩
    have hmul := Int.mul_ediv_cancel' (hv_div x hxX)
    apply hndvd
    refine ⟨q, ?_⟩
    rw [pow_succ, mul_assoc, ← hq, hmul]

-- Parity extension for IsAFF
private lemma isAFF_parity_insert {K : Finset ℤ} {b y : ℤ}
    (hb : b = 0 ∨ b = 1) (hKpar : ∀ x ∈ K, x % 2 = b)
    (hypar : y % 2 ≠ b) (hKAFF : IsAFF K) :
    IsAFF (insert y K) := by
  have hyNotK : y ∉ K := fun h => hypar (hKpar y h)
  intro A hA B hB hcard hsum
  by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B
  · have hA' : A.erase y ⊆ K := by
      intro z hz
      rcases Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase hz)) with rfl | hzK
      · exact False.elim (Finset.ne_of_mem_erase hz rfl)
      · exact hzK
    have hB' : B.erase y ⊆ K := by
      intro z hz
      rcases Finset.mem_insert.mp (hB (Finset.mem_of_mem_erase hz)) with rfl | hzK
      · exact False.elim (Finset.ne_of_mem_erase hz rfl)
      · exact hzK
    have hc' : (A.erase y).card = (B.erase y).card := by
      rw [Finset.card_erase_of_mem hyA, Finset.card_erase_of_mem hyB, hcard]
    have hs' : (A.erase y).sum id = (B.erase y).sum id := by
      have h1 := Finset.add_sum_erase A id hyA
      have h2 := Finset.add_sum_erase B id hyB
      simp only [id_eq] at h1 h2 hsum ⊢; omega
    have heq := hKAFF _ hA' _ hB' hc' hs'
    rw [← Finset.insert_erase hyA, ← Finset.insert_erase hyB, heq]
  · exfalso
    have hA' : A.erase y ⊆ K := by
      intro z hz
      rcases Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase hz)) with rfl | hzK
      · exact False.elim (Finset.ne_of_mem_erase hz rfl)
      · exact hzK
    have hBK : B ⊆ K := by
      intro z hz
      rcases Finset.mem_insert.mp (hB hz) with rfl | hzK
      · exact False.elim (hyB hz)
      · exact hzK
    have h1 := Finset.add_sum_erase A id hyA
    change y + (A.erase y).sum id = A.sum id at h1
    have hmodA' := sum_mod_eq (M := 2) (r := b) (by norm_num) (fun x hx => by rw [hKpar x (hA' hx)]; omega)
    have hmodB := sum_mod_eq (M := 2) (r := b) (by norm_num) (fun x hx => by rw [hKpar x (hBK hx)]; omega)
    have hAc : (A.erase y).card + 1 = B.card := by
      rw [Finset.card_erase_of_mem hyA, hcard]; have := Finset.card_pos.mpr ⟨y, hyA⟩; omega
    have hmod : (y + (A.erase y).sum id) % 2 = B.sum id % 2 := by rw [h1, hsum]
    rw [Int.add_emod, hmodA', hmodB] at hmod
    have : ((B.card : ℤ) * b) = ((A.erase y).card : ℤ) * b + b := by
      have : (B.card : ℤ) = ((A.erase y).card : ℤ) + 1 := by exact_mod_cast hAc.symm
      rw [this]; ring
    rw [this] at hmod
    rcases hb with rfl | rfl <;> omega
  · exfalso
    have hB' : B.erase y ⊆ K := by
      intro z hz
      rcases Finset.mem_insert.mp (hB (Finset.mem_of_mem_erase hz)) with rfl | hzK
      · exact False.elim (Finset.ne_of_mem_erase hz rfl)
      · exact hzK
    have hAK : A ⊆ K := by
      intro z hz
      rcases Finset.mem_insert.mp (hA hz) with rfl | hzK
      · exact False.elim (hyA hz)
      · exact hzK
    have h1 := Finset.add_sum_erase B id hyB
    change y + (B.erase y).sum id = B.sum id at h1
    have hmodB' := sum_mod_eq (M := 2) (r := b) (by norm_num) (fun x hx => by rw [hKpar x (hB' hx)]; omega)
    have hmodA := sum_mod_eq (M := 2) (r := b) (by norm_num) (fun x hx => by rw [hKpar x (hAK hx)]; omega)
    have hBc : (B.erase y).card + 1 = A.card := by
      rw [Finset.card_erase_of_mem hyB, ← hcard]; have := Finset.card_pos.mpr ⟨y, hyB⟩; omega
    have hmod : (y + (B.erase y).sum id) % 2 = A.sum id % 2 := by rw [h1, ← hsum]
    rw [Int.add_emod, hmodB', hmodA] at hmod
    have : ((A.card : ℤ) * b) = ((B.erase y).card : ℤ) * b + b := by
      have : (A.card : ℤ) = ((B.erase y).card : ℤ) + 1 := by exact_mod_cast hBc.symm
      rw [this]; ring
    rw [this] at hmod
    rcases hb with rfl | rfl <;> omega
  · have hAK : A ⊆ K := fun z hz => (Finset.mem_insert.mp (hA hz)).resolve_left (fun h => hyA (h ▸ hz))
    have hBK : B ⊆ K := fun z hz => (Finset.mem_insert.mp (hB hz)).resolve_left (fun h => hyB (h ▸ hz))
    exact hKAFF A hAK B hBK hcard hsum

-- Four ordered points a < b < c < d are AFF4 if a + d ≠ b + c
private lemma isAFF_four {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hne : a + d ≠ b + c) : IsAFF ({a, b, c, d} : Finset ℤ) := by
  intro A hA B hB hcard hsum
  by_contra hAB
  -- Check membership of each of a, b, c, d in A and B via 16x16 boolean split?
  -- Better: expand A.sum id and A.card via indicator bits for a,b,c,d!
  have hsum_ind : ∀ S : Finset ℤ, S ⊆ {a, b, c, d} →
      S.sum id = (if a ∈ S then a else 0) + (if b ∈ S then b else 0) +
                 (if c ∈ S then c else 0) + (if d ∈ S then d else 0) ∧
      (S.card : ℤ) = (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) +
                     (if c ∈ S then 1 else 0) + (if d ∈ S then 1 else 0) := by
    intro S hS
    have hSe : S = ({a, b, c, d} : Finset ℤ).filter (· ∈ S) := by
      ext x; simp only [Finset.mem_filter]; exact ⟨fun hx => ⟨hS hx, hx⟩, fun h => h.2⟩
    have h1 : S.sum id = ∑ x ∈ ({a, b, c, d} : Finset ℤ), if x ∈ S then x else 0 := by
      conv_lhs => rw [hSe]
      rw [Finset.sum_filter]; rfl
    have h2 : (S.card : ℤ) = ∑ x ∈ ({a, b, c, d} : Finset ℤ), if x ∈ S then (1 : ℤ) else 0 := by
      conv_lhs => rw [hSe]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp
    rw [h1, h2]
    have ha_ne : a ∉ ({b, c, d} : Finset ℤ) := by simp; omega
    have hb_ne : b ∉ ({c, d} : Finset ℤ) := by simp; omega
    have hc_ne : c ∉ ({d} : Finset ℤ) := by simp; omega
    rw [Finset.sum_insert ha_ne, Finset.sum_insert hb_ne, Finset.sum_insert hc_ne, Finset.sum_singleton]
    rw [Finset.sum_insert ha_ne, Finset.sum_insert hb_ne, Finset.sum_insert hc_ne, Finset.sum_singleton]
    exact ⟨by ring, by ring⟩
  rcases hsum_ind A hA with ⟨hAs, hAc⟩
  rcases hsum_ind B hB with ⟨hBs, hBc⟩
  have hdiff : ¬ ((a ∈ A ↔ a ∈ B) ∧ (b ∈ A ↔ b ∈ B) ∧ (c ∈ A ↔ c ∈ B) ∧ (d ∈ A ↔ d ∈ B)) := by
    intro ⟨ha, hb, hc, hd⟩
    apply hAB
    ext x
    constructor
    · intro hx
      have := hA hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> tauto
    · intro hx
      have := hB hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> tauto
  have hcardZ : (A.card : ℤ) = (B.card : ℤ) := by exact_mod_cast hcard
  by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> by_cases hcA : c ∈ A <;> by_cases hdA : d ∈ A <;>
  by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B <;> by_cases hcB : c ∈ B <;> by_cases hdB : d ∈ B <;>
  simp only [haA, hbA, hcA, hdA, haB, hbB, hcB, hdB, ↓reduceIte, iff_true, iff_false, true_and, and_true, not_true_eq_false, not_false_eq_true] at hAs hAc hBs hBc hdiff <;>
  omega

-- Helper: extract sorted list of exact length from Finset
private lemma sort_strict_length {P : Finset ℤ} :
    (P.sort (· ≤ ·)).length = P.card ∧
    (P.sort (· ≤ ·)).Pairwise (· < ·) ∧
    (∀ x, x ∈ P.sort (· ≤ ·) ↔ x ∈ P) := by
  refine ⟨Finset.length_sort (· ≤ ·), ?_, fun x => Finset.mem_sort (· ≤ ·)⟩
  have hle : (P.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort P (· ≤ ·)
  have hnd : (P.sort (· ≤ ·)).Nodup := Finset.sort_nodup P (· ≤ ·)
  exact hle.imp_of_mem (by
    intro a b _ _ hab
    exact hab) |>.and hnd |>.imp (fun ⟨hle', hne'⟩ => lt_of_le_of_ne hle' hne')

private lemma sum_four {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℤ).sum id = a + b + c + d := by
  have ha : a ∉ ({b, c, d} : Finset ℤ) := by simp; omega
  have hb : b ∉ ({c, d} : Finset ℤ) := by simp; omega
  have hc : c ∉ ({d} : Finset ℤ) := by simp; omega
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc, Finset.sum_singleton]
  simp only [id]; ring

-- Helper: 5-element set has two AFF4s with |R3 K ∩ R3 L| <= 3 and K.sum id < L.sum id
private lemma five_site_aff4_pair {P : Finset ℤ} (hcard : P.card = 5) :
    ∃ K L : Finset ℤ, K ⊆ P ∧ L ⊆ P ∧ K.card = 4 ∧ L.card = 4 ∧
      IsAFF K ∧ IsAFF L ∧ K.sum id < L.sum id ∧ (R3 K ∩ R3 L).card ≤ 3 := by
  rcases sort_strict_length (P := P) with ⟨hlen, hpw, hmem⟩
  rw [hcard] at hlen
  match hL : P.sort (· ≤ ·) with
  | [a, b, c, d, e] =>
    rw [hL] at hpw hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, List.forall_mem_nil, false_implies, implies_true, and_true] at hpw
    rcases hpw with ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩
    have hsubP : ∀ x, x ∈ ({a, b, c, d, e} : Finset ℤ) → x ∈ P := by
      intro x hx; rw [← hmem]; simp at hx ⊢; tauto
    -- Choose K from {a,b,c,d} or {a,b,c,e}
    have hK_ex : ∃ K : Finset ℤ, K ⊆ P ∧ K.card = 4 ∧ IsAFF K ∧
        (K = {a, b, c, d} ∨ K = {a, b, c, e}) := by
      by_cases h1 : a + d ≠ b + c
      · refine ⟨{a, b, c, d}, ?_, ?_, isAFF_four hab hbc hcd h1, Or.inl rfl⟩
        · intro x hx; apply hsubP; simp at hx ⊢; tauto
        · rw [Finset.card_insert_of_notMem (by simp; omega),
              Finset.card_insert_of_notMem (by simp; omega),
              Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      · refine ⟨{a, b, c, e}, ?_, ?_, isAFF_four hab hbc (lt_trans hcd hde) (by omega), Or.inr rfl⟩
        · intro x hx; apply hsubP; simp at hx ⊢; tauto
        · rw [Finset.card_insert_of_notMem (by simp; omega),
              Finset.card_insert_of_notMem (by simp; omega),
              Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    -- Choose L from {b,c,d,e} or {a,c,d,e}
    have hL_ex : ∃ L : Finset ℤ, L ⊆ P ∧ L.card = 4 ∧ IsAFF L ∧
        (L = {b, c, d, e} ∨ L = {a, c, d, e}) := by
      by_cases h2 : b + e ≠ c + d
      · refine ⟨{b, c, d, e}, ?_, ?_, isAFF_four hbc hcd hde h2, Or.inl rfl⟩
        · intro x hx; apply hsubP; simp at hx ⊢; tauto
        · rw [Finset.card_insert_of_notMem (by simp; omega),
              Finset.card_insert_of_notMem (by simp; omega),
              Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      · refine ⟨{a, c, d, e}, ?_, ?_, isAFF_four (lt_trans hab hbc) hcd hde (by omega), Or.inr rfl⟩
        · intro x hx; apply hsubP; simp at hx ⊢; tauto
        · rw [Finset.card_insert_of_notMem (by simp; omega),
              Finset.card_insert_of_notMem (by simp; omega),
              Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    rcases hK_ex with ⟨K, hKP, hKc, hKA, hKeq⟩
    rcases hL_ex with ⟨L, hLP, hLc, hLA, hLeq⟩
    refine ⟨K, L, hKP, hLP, hKc, hLc, hKA, hLA, ?_, ?_⟩
    · rcases hKeq with rfl | rfl <;> rcases hLeq with rfl | rfl
      · rw [sum_four hab hbc hcd, sum_four hbc hcd hde]; omega
      · rw [sum_four hab hbc hcd, sum_four hac hcd hde]; omega
      · rw [sum_four hab hbc hce, sum_four hbc hcd hde]; omega
      · rw [sum_four hab hbc hce, sum_four hac hcd hde]; omega
    · -- c + d + e ∈ R3 L and c + d + e ∉ R3 K
      have hmemL : c + d + e ∈ R3 L := by
        rcases hLeq with rfl | rfl
        · refine Finset.mem_image.mpr ⟨b, by simp, ?_⟩
          rw [sum_four hbc hcd hde]; omega
        · refine Finset.mem_image.mpr ⟨a, by simp, ?_⟩
          rw [sum_four hac hcd hde]; omega
      have hnotK : c + d + e ∉ R3 K := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩
        rcases hKeq with rfl | rfl
        · rw [sum_four hab hbc hcd] at heq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> omega
        · rw [sum_four hab hbc hce] at heq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> omega
      have hsub : R3 K ∩ R3 L ⊆ (R3 L).erase (c + d + e) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzK, hzL⟩
        exact Finset.mem_erase.mpr ⟨fun h => hnotK (h ▸ hzK), hzL⟩
      calc (R3 K ∩ R3 L).card ≤ ((R3 L).erase (c + d + e)).card := Finset.card_le_card hsub
        _ = (R3 L).card - 1 := Finset.card_erase_of_mem hmemL
        _ ≤ 4 - 1 := Nat.sub_le_sub_right (le_trans Finset.card_image_le (by omega)) 1
        _ = 3 := rfl
  | [] => rw [hL] at hlen; simp at hlen
  | [_] => rw [hL] at hlen; simp at hlen
  | [_, _] => rw [hL] at hlen; simp at hlen
  | [_, _, _] => rw [hL] at hlen; simp at hlen
  | [_, _, _, _] => rw [hL] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => rw [hL] at hlen; simp at hlen

-- Helper: 6-site R3 disjoint pair
private lemma six_site_r3_disjoint {P : Finset ℤ} (hcard : 6 ≤ P.card) :
    ∃ K L : Finset ℤ, K ⊆ P ∧ L ⊆ P ∧ K.card = 4 ∧ L.card = 4 ∧
      IsAFF K ∧ IsAFF L ∧ R3 K ∩ R3 L = ∅ := by
  rcases Finset.exists_subset_card_eq hcard with ⟨P6, hP6sub, hP6c⟩
  rcases sort_strict_length (P := P6) with ⟨hlen, hpw, hmem⟩
  rw [hP6c] at hlen
  match hL : P6.sort (· ≤ ·) with
  | [a, b, c, d, e, f] =>
    rw [hL] at hpw hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, List.forall_mem_nil, false_implies, implies_true, and_true] at hpw
    rcases hpw with ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩
    have hsubP : ∀ x, x ∈ ({a, b, c, d, e, f} : Finset ℤ) → x ∈ P := by
      intro x hx; apply hP6sub; rw [← hmem]; simp at hx ⊢; tauto
    have hK_ex : ∃ K : Finset ℤ, K ⊆ P ∧ K.card = 4 ∧ IsAFF K ∧
        (K = {a, b, c, d} ∨ K = {a, b, c, e}) := by
      by_cases h1 : a + d ≠ b + c
      · refine ⟨{a, b, c, d}, fun x hx => hsubP x (by simp at hx ⊢; tauto), ?_,
          isAFF_four hab hbc hcd h1, Or.inl rfl⟩
        rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      · refine ⟨{a, b, c, e}, fun x hx => hsubP x (by simp at hx ⊢; tauto), ?_,
          isAFF_four hab hbc (lt_trans hcd hde) (by omega), Or.inr rfl⟩
        rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hL_ex : ∃ L : Finset ℤ, L ⊆ P ∧ L.card = 4 ∧ IsAFF L ∧
        (L = {c, d, e, f} ∨ L = {b, d, e, f}) := by
      by_cases h2 : c + f ≠ d + e
      · refine ⟨{c, d, e, f}, fun x hx => hsubP x (by simp at hx ⊢; tauto), ?_,
          isAFF_four hcd hde hef h2, Or.inl rfl⟩
        rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      · refine ⟨{b, d, e, f}, fun x hx => hsubP x (by simp at hx ⊢; tauto), ?_,
          isAFF_four (lt_trans hbc hcd) hde hef (by omega), Or.inr rfl⟩
        rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    rcases hK_ex with ⟨K, hKP, hKc, hKA, hKeq⟩
    rcases hL_ex with ⟨L, hLP, hLc, hLA, hLeq⟩
    refine ⟨K, L, hKP, hLP, hKc, hLc, hKA, hLA, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzK, hzL⟩
    rcases Finset.mem_image.mp hzK with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hzL with ⟨v, hv, heq⟩
    rcases hKeq with rfl | rfl <;> rcases hLeq with rfl | rfl
    · rw [sum_four hab hbc hcd, sum_four hcd hde hef] at heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> omega
    · rw [sum_four hab hbc hcd, sum_four hbd hde hef] at heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> omega
    · rw [sum_four hab hbc hce, sum_four hcd hde hef] at heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> omega
    · rw [sum_four hab hbc hce, sum_four hbd hde hef] at heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> omega
  | [] => rw [hL] at hlen; simp at hlen
  | [_] => rw [hL] at hlen; simp at hlen
  | [_, _] => rw [hL] at hlen; simp at hlen
  | [_, _, _] => rw [hL] at hlen; simp at hlen
  | [_, _, _, _] => rw [hL] at hlen; simp at hlen
  | [_, _, _, _, _] => rw [hL] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rw [hL] at hlen; simp at hlen

-- Helper: 7-site R3 disjoint AND |R2 K ∩ R2 L| <= 3
private lemma seven_site_r3_r2 {P : Finset ℤ} (hcard : P.card = 7) :
    ∃ K L : Finset ℤ, K ⊆ P ∧ L ⊆ P ∧ K.card = 4 ∧ L.card = 4 ∧
      IsAFF K ∧ IsAFF L ∧ R3 K ∩ R3 L = ∅ ∧ (R2 K ∩ R2 L).card ≤ 3 := by
  rcases sort_strict_length (P := P) with ⟨hlen, hpw, hmem⟩
  rw [hcard] at hlen
  match hL : P.sort (· ≤ ·) with
  | [a, b, c, d, e, f, g] =>
    rw [hL] at hpw hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, List.forall_mem_nil, false_implies, implies_true, and_true] at hpw
    rcases hpw with ⟨⟨hab, hac, had, hae, haf, hag⟩, ⟨hbc, hbd, hbe, hbf, hbg⟩,
      ⟨hcd, hce, hcf, hcg⟩, ⟨hde, hdf, hdg⟩, ⟨hef, heg⟩, hfg⟩
    have hsubP : ∀ x, x ∈ ({a, b, c, d, e, f, g} : Finset ℤ) → x ∈ P := by
      intro x hx; rw [← hmem]; simp at hx ⊢; tauto
    have hK_ex : ∃ K : Finset ℤ, K ⊆ P ∧ K.card = 4 ∧ IsAFF K ∧
        (K = {a, b, c, d} ∨ K = {a, b, c, e}) := by
      by_cases h1 : a + d ≠ b + c
      · refine ⟨{a, b, c, d}, fun x hx => hsubP x (by simp at hx ⊢; tauto), ?_,
          isAFF_four hab hbc hcd h1, Or.inl rfl⟩
        rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      · refine ⟨{a, b, c, e}, fun x hx => hsubP x (by simp at hx ⊢; tauto), ?_,
          isAFF_four hab hbc (lt_trans hcd hde) (by omega), Or.inr rfl⟩
        rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hL_ex : ∃ L : Finset ℤ, L ⊆ P ∧ L.card = 4 ∧ IsAFF L ∧
        (L = {d, e, f, g} ∨ L = {c, e, f, g}) := by
      by_cases h2 : d + g ≠ e + f
      · refine ⟨{d, e, f, g}, fun x hx => hsubP x (by simp at hx ⊢; tauto), ?_,
          isAFF_four hde hef hfg h2, Or.inl rfl⟩
        rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      · refine ⟨{c, e, f, g}, fun x hx => hsubP x (by simp at hx ⊢; tauto), ?_,
          isAFF_four (lt_trans hcd hde) hef hfg (by omega), Or.inr rfl⟩
        rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    rcases hK_ex with ⟨K, hKP, hKc, hKA, hKeq⟩
    rcases hL_ex with ⟨L, hLP, hLc, hLA, hLeq⟩
    refine ⟨K, L, hKP, hLP, hKc, hLc, hKA, hLA, ?_, ?_⟩
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzK, hzL⟩
      rcases Finset.mem_image.mp hzK with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hzL with ⟨v, hv, heq⟩
      rcases hKeq with rfl | rfl <;> rcases hLeq with rfl | rfl
      · rw [sum_four hab hbc hcd, sum_four hde hef hfg] at heq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> omega
      · rw [sum_four hab hbc hcd, sum_four hce hef hfg] at heq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> omega
      · rw [sum_four hab hbc hce, sum_four hde hef hfg] at heq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> omega
      · rw [sum_four hab hbc hce, sum_four hce hef hfg] at heq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> omega
    · -- R2 K ∩ R2 L has size <= 3: every elem of R2 K except overrunK is <= bound,
      -- every elem of R2 L except overrunL is >= bound!
      have hbound : ∀ (h1 h2 h3 h4 m1 m2 m3 m4 : ℤ),
          h1 < h2 → h2 < h3 → h3 < h4 → m1 < m2 → m2 < m3 → m3 < m4 →
          h3 + h4 ≤ m1 + m2 →
          (R2 ({h1, h2, h3, h4} : Finset ℤ) ∩ R2 ({m1, m2, m3, m4} : Finset ℤ)).card ≤ 3 := by
        intro h1 h2 h3 h4 m1 m2 m3 m4 hh1 hh2 hh3 hm1 hm2 hm3 hsep
        have hsub : R2 ({h1, h2, h3, h4} : Finset ℤ) ∩ R2 ({m1, m2, m3, m4} : Finset ℤ) ⊆
            {h3 + h4, h2 + h3 + h4 - h1, m1 + m2 + m3 - m4} := by
          intro z hz
          rcases Finset.mem_inter.mp hz with ⟨hzK, hzL⟩
          rcases Finset.mem_image.mp hzK with ⟨⟨u1, u2⟩, hu, hzu⟩
          rcases Finset.mem_image.mp hzL with ⟨⟨v1, v2⟩, hv, hzv⟩
          simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hu hv
          rw [sum_four hh1 hh2 hh3] at hzu; rw [sum_four hm1 hm2 hm3] at hzv
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have hK_le : z ≤ h3 + h4 ∨ z = h2 + h3 + h4 - h1 := by
            rcases hu.1 with rfl | rfl | rfl | rfl <;> rcases hu.2 with rfl | rfl | rfl | rfl <;> omega
          have hL_ge : m1 + m2 ≤ z ∨ z = m1 + m2 + m3 - m4 := by
            rcases hv.1 with rfl | rfl | rfl | rfl <;> rcases hv.2 with rfl | rfl | rfl | rfl <;> omega
          omega
        exact le_trans (Finset.card_le_card hsub) (by
          calc ({h3 + h4, h2 + h3 + h4 - h1, m1 + m2 + m3 - m4} : Finset ℤ).card
              ≤ ({h2 + h3 + h4 - h1, m1 + m2 + m3 - m4} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({m1 + m2 + m3 - m4} : Finset ℤ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp)
      rcases hKeq with rfl | rfl <;> rcases hLeq with rfl | rfl
      · exact hbound a b c d d e f g hab hbc hcd hde hef hfg (by omega)
      · exact hbound a b c d c e f g hab hbc hcd (lt_trans hcd hde) hef hfg (by omega)
      · exact hbound a b c e d e f g hab hbc (lt_trans hcd hde) hde hef hfg (by omega)
      · exact hbound a b c e c e f g hab hbc (lt_trans hcd hde) (lt_trans hcd hde) hef hfg (by omega)
  | [] => rw [hL] at hlen; simp at hlen
  | [_] => rw [hL] at hlen; simp at hlen
  | [_, _] => rw [hL] at hlen; simp at hlen
  | [_, _, _] => rw [hL] at hlen; simp at hlen
  | [_, _, _, _] => rw [hL] at hlen; simp at hlen
  | [_, _, _, _, _] => rw [hL] at hlen; simp at hlen
  | [_, _, _, _, _, _] => rw [hL] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rw [hL] at hlen; simp at hlen

-- Helper: Sharp 6-site R2 <= 5 lemma
private lemma r2_neg_card (K L : Finset ℤ) :
    (R2 (K.image (fun x => -x)) ∩ R2 (L.image (fun x => -x))).card = (R2 K ∩ R2 L).card := by
  have hneg : ∀ S : Finset ℤ, R2 (S.image (fun x => -x)) = (R2 S).image (fun x => -x) := by
    intro S
    ext z
    simp only [R2, Finset.mem_image, Finset.mem_product, Prod.exists]
    have hsum : (S.image (fun x => -x)).sum id = -S.sum id := by
      rw [Finset.sum_image (fun x _ y _ h => neg_inj.mp h), ← Finset.sum_neg_distrib]; rfl
    constructor
    · rintro ⟨a, b, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
      refine ⟨S.sum id - x - y, ⟨x, y, ⟨hx, hy⟩, rfl⟩, ?_⟩
      rw [hsum]; omega
    · rintro ⟨w, ⟨x, y, ⟨hx, hy⟩, rfl⟩, rfl⟩
      refine ⟨-x, -y, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, ?_⟩
      rw [hsum]; omega
  have hint : (R2 K).image (fun x => -x) ∩ (R2 L).image (fun x => -x) = (R2 K ∩ R2 L).image (fun x => -x) := by
    ext z; simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩; exact ⟨x, ⟨hx, (neg_inj.mp hxy) ▸ hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, ⟨x, hy, rfl⟩⟩
  rw [hneg K, hneg L, hint, Finset.card_image_of_injective _ (fun x y h => neg_inj.mp h)]

private lemma six_site_r2_le5_ordered {a b c d e f : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f) :
    ∃ K L : Finset ℤ, K ⊆ {a, b, c, d, e, f} ∧ L ⊆ {a, b, c, d, e, f} ∧
      K.card = 4 ∧ L.card = 4 ∧ IsAFF K ∧ IsAFF L ∧ (R2 K ∩ R2 L).card ≤ 5 := by
  -- Helper for Case 2a (first non-affine, second affine)
  have hcase2a : ∀ (a1 b1 c1 d1 e1 f1 : ℤ),
      a1 < b1 → b1 < c1 → c1 < d1 → d1 < e1 → e1 < f1 →
      a1 + d1 = b1 + c1 → c1 + f1 ≠ d1 + e1 →
      ∃ K L : Finset ℤ, K ⊆ {a1, b1, c1, d1, e1, f1} ∧ L ⊆ {a1, b1, c1, d1, e1, f1} ∧
        K.card = 4 ∧ L.card = 4 ∧ IsAFF K ∧ IsAFF L ∧ (R2 K ∩ R2 L).card ≤ 5 := by
    intro a1 b1 c1 d1 e1 f1 h1 h2 h3 h4 h5 heq1 hne2
    refine ⟨{a1, b1, c1, e1}, {c1, d1, e1, f1},
      fun x hx => by simp at hx ⊢; tauto,
      fun x hx => by simp at hx ⊢; tauto,
      by rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
             Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton],
      by rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
             Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton],
      isAFF_four h1 h2 (lt_trans h3 h4) (by omega),
      isAFF_four h3 h4 h5 hne2, ?_⟩
    have hsub : R2 ({a1, b1, c1, e1} : Finset ℤ) ∩ R2 ({c1, d1, e1, f1} : Finset ℤ) ⊆
        {b1 + c1 + e1 - a1, c1 + d1, c1 + e1, c1 + d1 + e1 - f1, c1 + d1 + f1 - e1} := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzK, hzL⟩
      rcases Finset.mem_image.mp hzK with ⟨⟨u1, u2⟩, hu, hzu⟩
      rcases Finset.mem_image.mp hzL with ⟨⟨v1, v2⟩, hv, hzv⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rw [sum_four h1 h2 (lt_trans h3 h4)] at hzu; rw [sum_four h3 h4 h5] at hzv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hK_le : z ≤ c1 + e1 ∨ z = b1 + c1 + e1 - a1 := by
        rcases hu.1 with rfl | rfl | rfl | rfl <;> rcases hu.2 with rfl | rfl | rfl | rfl <;> omega
      have hL_gt : c1 + e1 < z ∨ z = c1 + d1 ∨ z = c1 + e1 ∨ z = c1 + d1 + e1 - f1 ∨ z = c1 + d1 + f1 - e1 := by
        rcases hv.1 with rfl | rfl | rfl | rfl <;> rcases hv.2 with rfl | rfl | rfl | rfl <;> omega
      omega
    exact le_trans (Finset.card_le_card hsub) (by
      calc ({b1 + c1 + e1 - a1, c1 + d1, c1 + e1, c1 + d1 + e1 - f1, c1 + d1 + f1 - e1} : Finset ℤ).card
          ≤ 5 := by
            refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
            refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
            refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
            refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
            simp)
  -- Helper for Case 3 with p <= z (both non-affine)
  have hcase3_le : ∀ (a1 b1 c1 d1 e1 f1 : ℤ),
      a1 < b1 → b1 < c1 → c1 < d1 → d1 < e1 → e1 < f1 →
      a1 + d1 = b1 + c1 → c1 + f1 = d1 + e1 → c1 - b1 ≤ e1 - d1 →
      ∃ K L : Finset ℤ, K ⊆ {a1, b1, c1, d1, e1, f1} ∧ L ⊆ {a1, b1, c1, d1, e1, f1} ∧
        K.card = 4 ∧ L.card = 4 ∧ IsAFF K ∧ IsAFF L ∧ (R2 K ∩ R2 L).card ≤ 5 := by
    intro a1 b1 c1 d1 e1 f1 h1 h2 h3 h4 h5 heq1 heq2 hpz
    let x := b1 - a1
    let p := c1 - b1
    let z := e1 - d1
    by_cases hspec : p = x ∧ z = 2 * x
    · -- Alternate pair {a1, b1, d1, f1} and {a1, c1, d1, f1}
      refine ⟨{a1, b1, d1, f1}, {a1, c1, d1, f1},
        fun w hw => by simp at hw ⊢; tauto,
        fun w hw => by simp at hw ⊢; tauto,
        by rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
               Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton],
        by rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
               Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton],
        isAFF_four h1 (lt_trans h2 h3) (lt_trans h4 h5) (by dsimp [x, p, z] at hspec; omega),
        isAFF_four (lt_trans h1 h2) h3 (lt_trans h4 h5) (by dsimp [x, p, z] at hspec; omega), ?_⟩
      have hsub : R2 ({a1, b1, d1, f1} : Finset ℤ) ∩ R2 ({a1, c1, d1, f1} : Finset ℤ) ⊆
          {2 * a1 + 3 * x, 2 * a1 + 6 * x, 2 * a1 + 7 * x, 2 * a1 + 8 * x, 2 * a1 + 9 * x} := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwK, hwL⟩
        rcases Finset.mem_image.mp hwK with ⟨⟨u1, u2⟩, hu, hwu⟩
        rcases Finset.mem_image.mp hwL with ⟨⟨v1, v2⟩, hv, hwv⟩
        simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rw [sum_four h1 (lt_trans h2 h3) (lt_trans h4 h5)] at hwu
        rw [sum_four (lt_trans h1 h2) h3 (lt_trans h4 h5)] at hwv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        dsimp [x, p, z] at hspec ⊢
        have hK : w = 2 * a1 - 2 * (b1 - a1) ∨ w = 2 * a1 + (b1 - a1) ∨ w = 2 * a1 + 3 * (b1 - a1) ∨
            w = 2 * a1 + 4 * (b1 - a1) ∨ w = 2 * a1 + 6 * (b1 - a1) ∨ w = 2 * a1 + 7 * (b1 - a1) ∨
            w = 2 * a1 + 8 * (b1 - a1) ∨ w = 2 * a1 + 9 * (b1 - a1) ∨ w = 2 * a1 + 10 * (b1 - a1) := by
          rcases hu.1 with rfl | rfl | rfl | rfl <;> rcases hu.2 with rfl | rfl | rfl | rfl <;> omega
        have hL : w = 2 * a1 - (b1 - a1) ∨ w = 2 * a1 + 2 * (b1 - a1) ∨ w = 2 * a1 + 3 * (b1 - a1) ∨
            w = 2 * a1 + 5 * (b1 - a1) ∨ w = 2 * a1 + 6 * (b1 - a1) ∨ w = 2 * a1 + 7 * (b1 - a1) ∨
            w = 2 * a1 + 8 * (b1 - a1) ∨ w = 2 * a1 + 9 * (b1 - a1) ∨ w = 2 * a1 + 11 * (b1 - a1) := by
          rcases hv.1 with rfl | rfl | rfl | rfl <;> rcases hv.2 with rfl | rfl | rfl | rfl <;> omega
        rcases hK with h | h | h | h | h | h | h | h | h
        · rcases hL with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> omega
        · rcases hL with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> omega
        · left; exact h
        · rcases hL with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> omega
        · right; left; exact h
        · right; right; left; exact h
        · right; right; right; left; exact h
        · right; right; right; right; exact h
        · rcases hL with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> omega
      exact le_trans (Finset.card_le_card hsub) (by
        refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
        refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
        refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
        refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
        simp)
    · -- Standard pair {a1, b1, c1, e1} and {b1, d1, e1, f1}
      let K : Finset ℤ := {a1, b1, c1, e1}
      let L : Finset ℤ := {b1, d1, e1, f1}
      refine ⟨K, L,
        fun w hw => by simp [K] at hw ⊢; tauto,
        fun w hw => by simp [L] at hw ⊢; tauto,
        by rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
               Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton],
        by rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
               Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton],
        isAFF_four h1 h2 (lt_trans h3 h4) (by omega),
        isAFF_four (lt_trans h2 h3) h4 h5 (by omega), ?_⟩
      let S1 := 2 * a1 + 4 * x + 2 * p + z
      let S2 := 2 * a1 + 3 * x + p + z
      let S3 := 2 * a1 + 2 * x + p
      let A := 2 * a1 + 4 * x + p + z
      let B := 2 * a1 + 4 * x + p
      let C := 2 * a1 + 3 * x + p
      have hsub6 : R2 K ∩ R2 L ⊆ {S1, S2, S3, A, B, C} := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwK, hwL⟩
        rcases Finset.mem_image.mp hwK with ⟨⟨u1, u2⟩, hu, hwu⟩
        rcases Finset.mem_image.mp hwL with ⟨⟨v1, v2⟩, hv, hwv⟩
        simp only [K, L, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hu hv
        dsimp only [K] at hwu; dsimp only [L] at hwv
        rw [sum_four h1 h2 (lt_trans h3 h4)] at hwu; rw [sum_four (lt_trans h2 h3) h4 h5] at hwv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hK_le : w ≤ S1 := by
          dsimp [S1, x, p, z]
          rcases hu.1 with rfl | rfl | rfl | rfl <;> rcases hu.2 with rfl | rfl | rfl | rfl <;> omega
        have hL_cases : S1 < w ∨ w = S1 ∨ w = S2 ∨ w = S3 ∨ w = A ∨ w = B ∨ w = C := by
          dsimp [S1, S2, S3, A, B, C, x, p, z]
          rcases hv.1 with rfl | rfl | rfl | rfl <;> rcases hv.2 with rfl | rfl | rfl | rfl <;> omega
        omega
      -- Helper to test membership in R2 K
      have hA_imp : A ∈ R2 K → p = x ∨ p = 2 * x := by
        intro hA
        rcases Finset.mem_image.mp hA with ⟨⟨u1, u2⟩, hu, hwu⟩
        simp only [K, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hu
        dsimp only [K] at hwu; rw [sum_four h1 h2 (lt_trans h3 h4)] at hwu
        dsimp [A, x, p, z] at hwu ⊢
        rcases hu.1 with rfl | rfl | rfl | rfl <;> rcases hu.2 with rfl | rfl | rfl | rfl <;> omega
      have hC_p2 : p = 2 * x → C ∈ R2 K → z = 3 * x := by
        intro hp2 hC
        rcases Finset.mem_image.mp hC with ⟨⟨u1, u2⟩, hu, hwu⟩
        simp only [K, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hu
        dsimp only [K] at hwu; rw [sum_four h1 h2 (lt_trans h3 h4)] at hwu
        dsimp [C, x, p, z] at hp2 hwu ⊢
        rcases hu.1 with rfl | rfl | rfl | rfl <;> rcases hu.2 with rfl | rfl | rfl | rfl <;> omega
      have hB_p2 : p = 2 * x → z = 3 * x → B ∉ R2 K := by
        intro hp2 hz3 hB
        rcases Finset.mem_image.mp hB with ⟨⟨u1, u2⟩, hu, hwu⟩
        simp only [K, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hu
        dsimp only [K] at hwu; rw [sum_four h1 h2 (lt_trans h3 h4)] at hwu
        dsimp [B, x, p, z] at hp2 hz3 hwu
        rcases hu.1 with rfl | rfl | rfl | rfl <;> rcases hu.2 with rfl | rfl | rfl | rfl <;> omega
      have hC_p1 : p = x → C ∈ R2 K → z = x ∨ z = 2 * x := by
        intro hp1 hC
        rcases Finset.mem_image.mp hC with ⟨⟨u1, u2⟩, hu, hwu⟩
        simp only [K, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hu
        dsimp only [K] at hwu; rw [sum_four h1 h2 (lt_trans h3 h4)] at hwu
        dsimp [C, x, p, z] at hp1 hwu ⊢
        rcases hu.1 with rfl | rfl | rfl | rfl <;> rcases hu.2 with rfl | rfl | rfl | rfl <;> omega
      -- Now show R2 K ∩ R2 L fits in a 5-element subset
      have hcard5 : ∀ (q1 q2 q3 q4 q5 : ℤ),
          R2 K ∩ R2 L ⊆ {q1, q2, q3, q4, q5} → (R2 K ∩ R2 L).card ≤ 5 := by
        intro q1 q2 q3 q4 q5 hsub
        exact le_trans (Finset.card_le_card hsub) (by
          refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
          refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
          refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
          refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
          simp)
      by_cases hA_in : A ∈ R2 K
      · rcases hA_imp hA_in with hp1 | hp2
        · by_cases hC_in : C ∈ R2 K
          · rcases hC_p1 hp1 hC_in with hz1 | hz2
            · -- B = S2!
              apply hcard5 S1 S2 S3 A C
              intro w hw
              have h6 := hsub6 hw
              have hBS2 : B = S2 := by dsimp [B, S2, x, p, z] at hz1 ⊢; omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at h6 ⊢
              rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
              · left; rfl
              · right; left; rfl
              · right; right; left; rfl
              · right; right; right; left; rfl
              · right; left; exact hBS2
              · right; right; right; right; rfl
            · exact False.elim (hspec ⟨hp1, hz2⟩)
          · apply hcard5 S1 S2 S3 A B
            intro w hw
            have h6 := hsub6 hw
            have hwK : w ∈ R2 K := (Finset.mem_inter.mp hw).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at h6 ⊢
            rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
            · left; rfl
            · right; left; rfl
            · right; right; left; rfl
            · right; right; right; left; rfl
            · right; right; right; right; rfl
            · exact False.elim (hC_in hwK)
        · by_cases hC_in : C ∈ R2 K
          · have hz3 := hC_p2 hp2 hC_in
            have hB_out := hB_p2 hp2 hz3
            apply hcard5 S1 S2 S3 A C
            intro w hw
            have h6 := hsub6 hw
            have hwK : w ∈ R2 K := (Finset.mem_inter.mp hw).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at h6 ⊢
            rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
            · left; rfl
            · right; left; rfl
            · right; right; left; rfl
            · right; right; right; left; rfl
            · exact False.elim (hB_out hwK)
            · right; right; right; right; rfl
          · apply hcard5 S1 S2 S3 A B
            intro w hw
            have h6 := hsub6 hw
            have hwK : w ∈ R2 K := (Finset.mem_inter.mp hw).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at h6 ⊢
            rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
            · left; rfl
            · right; left; rfl
            · right; right; left; rfl
            · right; right; right; left; rfl
            · right; right; right; right; rfl
            · exact False.elim (hC_in hwK)
      · apply hcard5 S1 S2 S3 B C
        intro w hw
        have h6 := hsub6 hw
        have hwK : w ∈ R2 K := (Finset.mem_inter.mp hw).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h6 ⊢
        rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
        · exact False.elim (hA_in hwK)
        · right; right; right; left; rfl
        · right; right; right; right; rfl
  -- Now dispatch the 4 cases of Case 1 / 2a / 2b / 3
  by_cases h1 : a + d ≠ b + c
  · by_cases h2 : c + f ≠ d + e
    · -- Case 1: both affine
      refine ⟨{a, b, c, d}, {c, d, e, f},
        fun x hx => by simp at hx ⊢; tauto,
        fun x hx => by simp at hx ⊢; tauto,
        by rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
               Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton],
        by rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
               Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton],
        isAFF_four hab hbc hcd h1, isAFF_four hcd hde hef h2, ?_⟩
      have hsub : R2 ({a, b, c, d} : Finset ℤ) ∩ R2 ({c, d, e, f} : Finset ℤ) ⊆
          {c + d, b + c + d - a, c + d + e - f} := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzK, hzL⟩
        rcases Finset.mem_image.mp hzK with ⟨⟨u1, u2⟩, hu, hzu⟩
        rcases Finset.mem_image.mp hzL with ⟨⟨v1, v2⟩, hv, hzv⟩
        simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rw [sum_four hab hbc hcd] at hzu; rw [sum_four hcd hde hef] at hzv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hK_le : z ≤ c + d ∨ z = b + c + d - a := by
          rcases hu.1 with rfl | rfl | rfl | rfl <;> rcases hu.2 with rfl | rfl | rfl | rfl <;> omega
        have hL_ge : c + d ≤ z ∨ z = c + d + e - f := by
          rcases hv.1 with rfl | rfl | rfl | rfl <;> rcases hv.2 with rfl | rfl | rfl | rfl <;> omega
        omega
      exact le_trans (Finset.card_le_card hsub) (by
        calc ({c + d, b + c + d - a, c + d + e - f} : Finset ℤ).card
            ≤ ({b + c + d - a, c + d + e - f} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({c + d + e - f} : Finset ℤ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ 5 := by simp)
    · -- Case 2b: reflect to Case 2a via x ↦ -x
      push_neg at h2
      rcases hcase2a (-f) (-e) (-d) (-c) (-b) (-a) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) with ⟨K', L', hK's, hL's, hK'c, hL'c, hK'a, hL'a, hR2⟩
      refine ⟨K'.image (fun x => -x), L'.image (fun x => -x), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have := hK's hy; simp at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have := hL's hy; simp at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · rw [Finset.card_image_of_injective _ (fun x y h => neg_inj.mp h), hK'c]
      · rw [Finset.card_image_of_injective _ (fun x y h => neg_inj.mp h), hL'c]
      · have : K'.image (fun x => -x) = K'.image (fun x => (-1) * x + 0) := by ext; simp
        rw [this]; exact (isAFF_image_affine (m := -1) (c := 0) (by norm_num)).mpr hK'a
      · have : L'.image (fun x => -x) = L'.image (fun x => (-1) * x + 0) := by ext; simp
        rw [this]; exact (isAFF_image_affine (m := -1) (c := 0) (by norm_num)).mpr hL'a
      · rw [r2_neg_card]; exact hR2
  · push_neg at h1
    by_cases h2 : c + f ≠ d + e
    · exact hcase2a a b c d e f hab hbc hcd hde hef h1 h2
    · push_neg at h2
      by_cases hpz : c - b ≤ e - d
      · exact hcase3_le a b c d e f hab hbc hcd hde hef h1 h2 hpz
      · -- Reflect to Case 3 with p <= z
        rcases hcase3_le (-f) (-e) (-d) (-c) (-b) (-a) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) with ⟨K', L', hK's, hL's, hK'c, hL'c, hK'a, hL'a, hR2⟩
        refine ⟨K'.image (fun x => -x), L'.image (fun x => -x), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          have := hK's hy; simp at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          have := hL's hy; simp at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · rw [Finset.card_image_of_injective _ (fun x y h => neg_inj.mp h), hK'c]
        · rw [Finset.card_image_of_injective _ (fun x y h => neg_inj.mp h), hL'c]
        · have : K'.image (fun x => -x) = K'.image (fun x => (-1) * x + 0) := by ext; simp
          rw [this]; exact (isAFF_image_affine (m := -1) (c := 0) (by norm_num)).mpr hK'a
        · have : L'.image (fun x => -x) = L'.image (fun x => (-1) * x + 0) := by ext; simp
          rw [this]; exact (isAFF_image_affine (m := -1) (c := 0) (by norm_num)).mpr hL'a
        · rw [r2_neg_card]; exact hR2

private lemma six_site_r2_le5 {P : Finset ℤ} (hcard : P.card = 6) :
    ∃ K L : Finset ℤ, K ⊆ P ∧ L ⊆ P ∧ K.card = 4 ∧ L.card = 4 ∧
      IsAFF K ∧ IsAFF L ∧ (R2 K ∩ R2 L).card ≤ 5 := by
  rcases sort_strict_length (P := P) with ⟨hlen, hpw, hmem⟩
  rw [hcard] at hlen
  match hL : P.sort (· ≤ ·) with
  | [a, b, c, d, e, f] =>
    rw [hL] at hpw hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, List.forall_mem_nil, false_implies, implies_true, and_true] at hpw
    rcases hpw with ⟨⟨hab, _, _, _, _⟩, ⟨hbc, _, _, _⟩, ⟨hcd, _, _⟩, ⟨hde, _⟩, hef⟩
    rcases six_site_r2_le5_ordered hab hbc hcd hde hef with ⟨K, L, hKs, hLs, hKc, hLc, hKa, hLa, hR2⟩
    refine ⟨K, L, ?_, ?_, hKc, hLc, hKa, hLa, hR2⟩
    · intro x hx; rw [← hmem]; have := hKs hx; simp at this ⊢; tauto
    · intro x hx; rw [← hmem]; have := hLs hx; simp at this ⊢; tauto
  | [] => rw [hL] at hlen; simp at hlen
  | [_] => rw [hL] at hlen; simp at hlen
  | [_, _] => rw [hL] at hlen; simp at hlen
  | [_, _, _] => rw [hL] at hlen; simp at hlen
  | [_, _, _, _] => rw [hL] at hlen; simp at hlen
  | [_, _, _, _, _] => rw [hL] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rw [hL] at hlen; simp at hlen

-- Parity decomposition of P3(insert y K) ∪ {exc}
private lemma palette_parity_split {K : Finset ℤ} {b y a t : ℤ}
    (hb : b = 0 ∨ b = 1) (hKpar : ∀ x ∈ K, x % 2 = b) (hKc : K.card = 4)
    (hypar : y % 2 ≠ b) (haodd : a % 2 = 1)
    (ht : InP3 (insert y K) t ∨ t = -a - (insert y K).sum id) :
    (t % 2 = b → t ∈ R3 K ∨ t = -a - K.sum id - y) ∧
    (t % 2 ≠ b → t ∈ (R2 K).image (fun z => y + z) ∨ t = K.sum id - y) := by
  have hyNotK : y ∉ K := fun h => hypar (hKpar y h)
  have hKsum_even : K.sum id % 2 = 0 := by
    have := sum_mod_eq (M := 2) (r := b) (by norm_num) (fun x hx => by rw [hKpar x hx]; omega)
    rw [hKc] at this; rcases hb with rfl | rfl <;> omega
  have hins_sum : (insert y K).sum id = y + K.sum id := by
    rw [Finset.sum_insert hyNotK]; rfl
  constructor
  · intro htb
    rcases ht with ⟨u, hu, v, hv, rfl⟩ | rfl
    · rw [hins_sum] at htb ⊢
      rcases Finset.mem_insert.mp hu with rfl | huK <;> rcases Finset.mem_insert.mp hv with rfl | hvK
      · rcases hb with rfl | rfl <;> omega
      · left; exact Finset.mem_image.mpr ⟨v, hvK, by omega⟩
      · left; exact Finset.mem_image.mpr ⟨u, huK, by omega⟩
      · have huP := hKpar u huK; have hvP := hKpar v hvK
        rcases hb with rfl | rfl <;> omega
    · right; rw [hins_sum]; omega
  · intro htnb
    rcases ht with ⟨u, hu, v, hv, rfl⟩ | rfl
    · rw [hins_sum] at htnb ⊢
      rcases Finset.mem_insert.mp hu with rfl | huK <;> rcases Finset.mem_insert.mp hv with rfl | hvK
      · right; omega
      · have hvP := hKpar v hvK; rcases hb with rfl | rfl <;> omega
      · have huP := hKpar u huK; rcases hb with rfl | rfl <;> omega
      · left
        refine Finset.mem_image.mpr ⟨K.sum id - u - v, ?_, by omega⟩
        exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨huK, hvK⟩, rfl⟩
    · rw [hins_sum] at htnb; rcases hb with rfl | rfl <;> omega

-- Cap on Q-targets: |W_Q| <= |E| + 2, and if |E| <= 5 and |Q| >= 2 then |W_Q| <= 6
private lemma q_cap_le_add2 {W E : Finset ℤ} {y TK TL : ℤ}
    (hsub : W ⊆ E.image (fun z => y + z) ∪ {TK - y, TL - y}) :
    W.card ≤ E.card + 2 := by
  calc W.card ≤ (E.image (fun z => y + z) ∪ {TK - y, TL - y}).card := Finset.card_le_card hsub
    _ ≤ (E.image (fun z => y + z)).card + ({TK - y, TL - y} : Finset ℤ).card := Finset.card_union_le _ _
    _ ≤ E.card + 2 := Nat.add_le_add Finset.card_image_le (Finset.card_le_two)

private lemma q_cap_le6_of_two_y {W E : Finset ℤ} {y1 y2 TK TL : ℤ}
    (hyne : y1 ≠ y2) (hE : E.card ≤ 5)
    (h1 : W ⊆ E.image (fun z => y1 + z) ∪ {TK - y1, TL - y1})
    (h2 : W ⊆ E.image (fun z => y2 + z) ∪ {TK - y2, TL - y2}) :
    W.card ≤ 6 := by
  by_contra hgt
  have hW7 : 7 ≤ W.card := by omega
  have hsum_of : ∀ y : ℤ, W ⊆ E.image (fun z => y + z) ∪ {TK - y, TL - y} →
      W.sum id = E.sum id + TK + TL + 3 * y := by
    intro y hsub
    have hcard_le : (E.image (fun z => y + z) ∪ {TK - y, TL - y}).card ≤ 7 := by
      calc (E.image (fun z => y + z) ∪ {TK - y, TL - y}).card
          ≤ (E.image (fun z => y + z)).card + ({TK - y, TL - y} : Finset ℤ).card := Finset.card_union_le _ _
        _ ≤ E.card + 2 := Nat.add_le_add Finset.card_image_le Finset.card_le_two
        _ ≤ 7 := by omega
    have hWeq : W = E.image (fun z => y + z) ∪ {TK - y, TL - y} :=
      Finset.eq_of_subset_of_card_le hsub (le_trans hcard_le hW7)
    have hcard_eq : (E.image (fun z => y + z) ∪ {TK - y, TL - y}).card = 7 := by
      have := hWeq ▸ hW7; omega
    have hEcard5 : E.card = 5 := by
      have h1' := Finset.card_union_le (E.image (fun z => y + z)) {TK - y, TL - y}
      have h2' : (E.image (fun z => y + z)).card ≤ E.card := Finset.card_image_le
      have h3' : ({TK - y, TL - y} : Finset ℤ).card ≤ 2 := Finset.card_le_two
      omega
    have hpair_card : ({TK - y, TL - y} : Finset ℤ).card = 2 := by
      have h1' := Finset.card_union_le (E.image (fun z => y + z)) {TK - y, TL - y}
      have h2' : (E.image (fun z => y + z)).card ≤ E.card := Finset.card_image_le
      have h3' : ({TK - y, TL - y} : Finset ℤ).card ≤ 2 := Finset.card_le_two
      omega
    have hdisj : Disjoint (E.image (fun z => y + z)) {TK - y, TL - y} := by
      have hinc := Finset.card_union_add_card_inter (E.image (fun z => y + z)) {TK - y, TL - y}
      have h2' : (E.image (fun z => y + z)).card = 5 := by
        rw [Finset.card_image_of_injective _ (fun a b hab => by omega), hEcard5]
      have hinter0 : (E.image (fun z => y + z) ∩ {TK - y, TL - y}).card = 0 := by omega
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
    have hTKne : TK - y ≠ TL - y := by
      intro h; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hpair_card; omega
    rw [hWeq, Finset.sum_union hdisj, Finset.sum_pair hTKne,
        Finset.sum_image (fun a _ b _ hab => by omega)]
    dsimp only [id]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hEcard5]
    have hEid : (∑ x ∈ E, x) = E.sum id := rfl
    rw [hEid]
    simp only [Nat.cast_ofNat]
    omega
  have hs1 := hsum_of y1 h1
  have hs2 := hsum_of y2 h2
  omega

-- Main normalized contradiction engine for v = 3 (and also handles ordinary v >= 4!)
-- Given U (size p in 9..13, AFF6-free, both parities nonempty), W (target set of size q),
-- and the blocker property for every AFF5 F' ⊆ U:
--   ∀ t ∈ W, InP3 F' t ∨ (withExc ∧ t = -a - F'.sum id)
-- we derive bounds on W.card (or W_P, W_Q).
private lemma normalized_target_caps
    (hOdd8 : ∀ S : Finset ℤ, S.card = 8 → (∀ x ∈ S, 0 < x ∧ x % 2 = 1) →
      ∃ T ⊆ S, T.card = 5 ∧ IsDissoc T)
    {U W : Finset ℤ} {a : ℤ} (haodd : a % 2 = 1)
    (hU_noAFF6 : ∀ T ⊆ U, T.card = 6 → ¬ IsAFF T)
    (hU0 : (U.filter (fun u => u % 2 = 0)).Nonempty)
    (hU1 : (U.filter (fun u => u % 2 = 1)).Nonempty)
    (hblock : ∀ F' ⊆ U, F'.card = 5 → IsAFF F' →
      ∀ t ∈ W, InP3 F' t ∨ t = -a - F'.sum id) :
    let U0 := U.filter (fun u => u % 2 = 0)
    let U1 := U.filter (fun u => u % 2 = 1)
    let W0 := W.filter (fun t => t % 2 = 0)
    let W1 := W.filter (fun t => t % 2 = 1)
    U0.card ≤ 7 ∧ U1.card ≤ 7 ∧
    -- P-side caps (with |Q| >= 2)
    (U0.card = 5 → 2 ≤ U1.card → W0.card ≤ 3) ∧
    (U1.card = 5 → 2 ≤ U0.card → W1.card ≤ 3) ∧
    (6 ≤ U0.card → 2 ≤ U1.card → W0.card = 0) ∧
    (6 ≤ U1.card → 2 ≤ U0.card → W1.card = 0) ∧
    -- P-side cap for |P|=7 with |Q| >= 1 (even single y): W_P <= 2
    (U0.card = 7 → 1 ≤ U1.card → W0.card ≤ 2) ∧
    (U1.card = 7 → 1 ≤ U0.card → W1.card ≤ 2) ∧
    -- Q-side caps
    (U0.card = 7 → 1 ≤ U1.card → W1.card ≤ 5) ∧
    (U1.card = 7 → 1 ≤ U0.card → W0.card ≤ 5) ∧
    (U0.card = 6 → 2 ≤ U1.card → W1.card ≤ 6) ∧
    (U1.card = 6 → 2 ≤ U0.card → W0.card ≤ 6) := by
  intro U0 U1 W0 W1
  -- First, neither parity side has >= 8 elements (else AFF5 + opposite point => AFF6)
  have hside_le7 : ∀ (b : ℤ), (b = 0 ∨ b = 1) →
      (U.filter (fun u => u % 2 ≠ b)).Nonempty →
      (U.filter (fun u => u % 2 = b)).card ≤ 7 := by
    intro b hb ⟨y, hy⟩
    by_contra hgt
    have h8 : 8 ≤ (U.filter (fun u => u % 2 = b)).card := by omega
    rcases aff8_of_odd8 hOdd8 h8 with ⟨F, hFsub, hFc, hFAFF⟩
    have hyU : y ∈ U := (Finset.mem_filter.mp hy).1
    have hypar : y % 2 ≠ b := (Finset.mem_filter.mp hy).2
    have hFpar : ∀ x ∈ F, x % 2 = b := fun x hx => (Finset.mem_filter.mp (hFsub hx)).2
    have hyNotF : y ∉ F := fun h => hypar (hFpar y h)
    have hAFF6 := isAFF_parity_insert hb hFpar hypar hFAFF
    have hsub6 : insert y F ⊆ U := Finset.insert_subset hyU (Finset.Subset.trans hFsub (Finset.filter_subset _ _))
    have hc6 : (insert y F).card = 6 := by rw [Finset.card_insert_of_notMem hyNotF, hFc]
    exact hU_noAFF6 (insert y F) hsub6 hc6 hAFF6
  -- Generic helper for one side P (parity b) and opposite side Q (parity ≠ b)
  have hside_caps : ∀ (b : ℤ), (b = 0 ∨ b = 1) →
      let P := U.filter (fun u => u % 2 = b)
      let Q := U.filter (fun u => u % 2 ≠ b)
      let WP := W.filter (fun t => t % 2 = b)
      let WQ := W.filter (fun t => t % 2 ≠ b)
      (P.card = 5 → 2 ≤ Q.card → WP.card ≤ 3) ∧
      (6 ≤ P.card → 2 ≤ Q.card → WP.card = 0) ∧
      (P.card = 7 → 1 ≤ Q.card → WP.card ≤ 2) ∧
      (P.card = 7 → 1 ≤ Q.card → WQ.card ≤ 5) ∧
      (P.card = 6 → 2 ≤ Q.card → WQ.card ≤ 6) := by
    intro b hb P Q WP WQ
    have hP_use : ∀ (K : Finset ℤ) (y : ℤ), K ⊆ P → K.card = 4 → IsAFF K → y ∈ Q →
        (∀ t ∈ WP, t ∈ R3 K ∨ t = -a - K.sum id - y) ∧
        (∀ t ∈ WQ, t ∈ (R2 K).image (fun z => y + z) ∨ t = K.sum id - y) := by
      intro K y hKP hKc hKA hyQ
      have hKpar : ∀ x ∈ K, x % 2 = b := fun x hx => (Finset.mem_filter.mp (hKP hx)).2
      have hyU : y ∈ U := (Finset.mem_filter.mp hyQ).1
      have hypar : y % 2 ≠ b := (Finset.mem_filter.mp hyQ).2
      have hyNotK : y ∉ K := fun h => hypar (hKpar y h)
      have hFsub : insert y K ⊆ U := Finset.insert_subset hyU (Finset.Subset.trans hKP (Finset.filter_subset _ _))
      have hFc : (insert y K).card = 5 := by rw [Finset.card_insert_of_notMem hyNotK, hKc]
      have hFAFF : IsAFF (insert y K) := isAFF_parity_insert hb hKpar hypar hKA
      constructor
      · intro t ht
        have htW := (Finset.mem_filter.mp ht).1
        have htb := (Finset.mem_filter.mp ht).2
        exact (palette_parity_split hb hKpar hKc hypar haodd (hblock _ hFsub hFc hFAFF t htW)).1 htb
      · intro t ht
        have htW := (Finset.mem_filter.mp ht).1
        have htnb := (Finset.mem_filter.mp ht).2
        exact (palette_parity_split hb hKpar hKc hypar haodd (hblock _ hFsub hFc hFAFF t htW)).2 htnb
    have htwoQ : 2 ≤ Q.card → ∃ y1 ∈ Q, ∃ y2 ∈ Q, y1 ≠ y2 := by
      intro h2
      rcases Finset.one_lt_card.mp (by omega : 1 < Q.card) with ⟨y1, hy1, y2, hy2, hne⟩
      exact ⟨y1, hy1, y2, hy2, hne⟩
    have hremove_exc : ∀ (K : Finset ℤ), K ⊆ P → K.card = 4 → IsAFF K → 2 ≤ Q.card →
        WP ⊆ R3 K := by
      intro K hKP hKc hKA hQ2 t ht
      rcases htwoQ hQ2 with ⟨y1, hy1, y2, hy2, hne⟩
      have h1 := (hP_use K y1 hKP hKc hKA hy1).1 t ht
      have h2 := (hP_use K y2 hKP hKc hKA hy2).1 t ht
      rcases h1 with hm | he1
      · exact hm
      · rcases h2 with hm | he2
        · exact hm
        · omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- P.card = 5, 2 <= Q.card => WP.card <= 3
      intro hP5 hQ2
      rcases five_site_aff4_pair hP5 with ⟨K, L, hKP, hLP, hKc, hLc, hKA, hLA, _, hR3⟩
      have hsub : WP ⊆ R3 K ∩ R3 L :=
        Finset.subset_inter (hremove_exc K hKP hKc hKA hQ2) (hremove_exc L hLP hLc hLA hQ2)
      exact le_trans (Finset.card_le_card hsub) hR3
    · -- 6 <= P.card, 2 <= Q.card => WP.card = 0
      intro hP6 hQ2
      rcases six_site_r3_disjoint hP6 with ⟨K, L, hKP, hLP, hKc, hLc, hKA, hLA, hdisj⟩
      have hsub : WP ⊆ R3 K ∩ R3 L :=
        Finset.subset_inter (hremove_exc K hKP hKc hKA hQ2) (hremove_exc L hLP hLc hLA hQ2)
      rw [hdisj] at hsub
      exact Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
    · -- P.card = 7, 1 <= Q.card => WP.card <= 2
      intro hP7 hQ1
      rcases Finset.card_pos.mp (by omega : 0 < Q.card) with ⟨y, hy⟩
      rcases seven_site_r3_r2 hP7 with ⟨K, L, hKP, hLP, hKc, hLc, hKA, hLA, hR3d, _⟩
      have h1 := (hP_use K y hKP hKc hKA hy).1
      have h2 := (hP_use L y hLP hLc hLA hy).1
      have hsub : WP ⊆ {-a - K.sum id - y, -a - L.sum id - y} := by
        intro t ht
        rcases h1 t ht with htK | htKe
        · rcases h2 t ht with htL | htLe
          · exfalso
            have : t ∈ R3 K ∩ R3 L := Finset.mem_inter.mpr ⟨htK, htL⟩
            rw [hR3d] at this; exact Finset.notMem_empty t this
          · simp [htLe]
        · simp [htKe]
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    · -- P.card = 7, 1 <= Q.card => WQ.card <= 5
      intro hP7 hQ1
      rcases Finset.card_pos.mp (by omega : 0 < Q.card) with ⟨y, hy⟩
      rcases seven_site_r3_r2 hP7 with ⟨K, L, hKP, hLP, hKc, hLc, hKA, hLA, _, hR2⟩
      have h1 := (hP_use K y hKP hKc hKA hy).2
      have h2 := (hP_use L y hLP hLc hLA hy).2
      have hsub : WQ ⊆ (R2 K ∩ R2 L).image (fun z => y + z) ∪ {K.sum id - y, L.sum id - y} := by
        intro t ht
        rcases h1 t ht with htK | htKe
        · rcases h2 t ht with htL | htLe
          · rcases Finset.mem_image.mp htK with ⟨z1, hz1, rfl⟩
            rcases Finset.mem_image.mp htL with ⟨z2, hz2, hzeq⟩
            have hzz : z1 = z2 := by omega
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hz1, hzz ▸ hz2⟩))
          · exact Finset.mem_union_right _ (by simp [htLe])
        · exact Finset.mem_union_right _ (by simp [htKe])
      exact le_trans (q_cap_le_add2 hsub) (by omega)
    · -- P.card = 6, 2 <= Q.card => WQ.card <= 6
      intro hP6 hQ2
      rcases htwoQ hQ2 with ⟨y1, hy1, y2, hy2, hne⟩
      rcases six_site_r2_le5 hP6 with ⟨K, L, hKP, hLP, hKc, hLc, hKA, hLA, hR2⟩
      have hmk : ∀ y ∈ Q, WQ ⊆ (R2 K ∩ R2 L).image (fun z => y + z) ∪ {K.sum id - y, L.sum id - y} := by
        intro y hy t ht
        rcases (hP_use K y hKP hKc hKA hy).2 t ht with htK | htKe
        · rcases (hP_use L y hLP hLc hLA hy).2 t ht with htL | htLe
          · rcases Finset.mem_image.mp htK with ⟨z1, hz1, rfl⟩
            rcases Finset.mem_image.mp htL with ⟨z2, hz2, hzeq⟩
            have hzz : z1 = z2 := by omega
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hz1, hzz ▸ hz2⟩))
          · exact Finset.mem_union_right _ (by simp [htLe])
        · exact Finset.mem_union_right _ (by simp [htKe])
      exact q_cap_le6_of_two_y hne hR2 (hmk y1 hy1) (hmk y2 hy2)
  have h0eq : U.filter (fun u => u % 2 ≠ 0) = U1 := by
    ext u; simp only [U1, Finset.mem_filter]; constructor <;> intro ⟨hu, hm⟩ <;> exact ⟨hu, by omega⟩
  have h1eq : U.filter (fun u => u % 2 ≠ 1) = U0 := by
    ext u; simp only [U0, Finset.mem_filter]; constructor <;> intro ⟨hu, hm⟩ <;> exact ⟨hu, by omega⟩
  have hW0eq : W.filter (fun t => t % 2 ≠ 0) = W1 := by
    ext t; simp only [W1, Finset.mem_filter]; constructor <;> intro ⟨ht, hm⟩ <;> exact ⟨ht, by omega⟩
  have hW1eq : W.filter (fun t => t % 2 ≠ 1) = W0 := by
    ext t; simp only [W0, Finset.mem_filter]; constructor <;> intro ⟨ht, hm⟩ <;> exact ⟨ht, by omega⟩
  have hU0le : U0.card ≤ 7 := hside_le7 0 (Or.inl rfl) (by rw [h0eq]; exact hU1)
  have hU1le : U1.card ≤ 7 := hside_le7 1 (Or.inr rfl) (by rw [h1eq]; exact hU0)
  have hc0 := hside_caps 0 (Or.inl rfl)
  have hc1 := hside_caps 1 (Or.inr rfl)
  dsimp only at hc0 hc1
  rw [h0eq, hW0eq] at hc0
  rw [h1eq, hW1eq] at hc1
  exact ⟨hU0le, hU1le, hc0.1, hc1.1, hc0.2.1, hc1.2.1, hc0.2.2.1, hc1.2.2.1,
         hc0.2.2.2.1, hc1.2.2.2.1, hc0.2.2.2.2, hc1.2.2.2.2⟩

-- Helper: AFF6-free U with >= 9 elements and both parities nonempty has two AFF5s with distinct sums
private lemma two_aff5_distinct_sums
    (hOdd8 : ∀ S : Finset ℤ, S.card = 8 → (∀ x ∈ S, 0 < x ∧ x % 2 = 1) →
      ∃ T ⊆ S, T.card = 5 ∧ IsDissoc T)
    {U : Finset ℤ} (hcard : 9 ≤ U.card)
    (hU_noAFF6 : ∀ T ⊆ U, T.card = 6 → ¬ IsAFF T)
    (hU0 : (U.filter (fun u => u % 2 = 0)).Nonempty)
    (hU1 : (U.filter (fun u => u % 2 = 1)).Nonempty) :
    ∃ F1 F2 : Finset ℤ, F1 ⊆ U ∧ F2 ⊆ U ∧ F1.card = 5 ∧ F2.card = 5 ∧
      IsAFF F1 ∧ IsAFF F2 ∧ F1.sum id ≠ F2.sum id := by
  let U0 := U.filter (fun u => u % 2 = 0)
  let U1 := U.filter (fun u => u % 2 = 1)
  have hsplit : U0.card + U1.card = U.card := by
    have hUeq : U0 ∪ U1 = U := by
      ext u; simp only [U0, U1, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro h; by_cases hm : u % 2 = 0; left; exact ⟨h, hm⟩; right; exact ⟨h, by omega⟩
    have hdisj : Disjoint U0 U1 := by
      rw [Finset.disjoint_left]; intro u h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hUeq]
  have hle7 : ∀ (b : ℤ), (b = 0 ∨ b = 1) →
      (U.filter (fun u => u % 2 ≠ b)).Nonempty → (U.filter (fun u => u % 2 = b)).card ≤ 7 := by
    intro b hb ⟨y, hy⟩
    by_contra hgt
    rcases aff8_of_odd8 hOdd8 (by omega : 8 ≤ (U.filter (fun u => u % 2 = b)).card) with ⟨F, hFs, hFc, hFA⟩
    have hyU := (Finset.mem_filter.mp hy).1
    have hypar := (Finset.mem_filter.mp hy).2
    have hFpar : ∀ x ∈ F, x % 2 = b := fun x hx => (Finset.mem_filter.mp (hFs hx)).2
    have hyNotF : y ∉ F := fun h => hypar (hFpar y h)
    exact hU_noAFF6 (insert y F) (Finset.insert_subset hyU (Finset.Subset.trans hFs (Finset.filter_subset _ _)))
      (by rw [Finset.card_insert_of_notMem hyNotF, hFc]) (isAFF_parity_insert hb hFpar hypar hFA)
  have hU0le : U0.card ≤ 7 := hle7 0 (Or.inl rfl) (by
    convert hU1 using 1; ext u; simp only [U1, Finset.mem_filter]; constructor <;> intro ⟨h, m⟩ <;> exact ⟨h, by omega⟩)
  have hU1le : U1.card ≤ 7 := hle7 1 (Or.inr rfl) (by
    convert hU0 using 1; ext u; simp only [U0, Finset.mem_filter]; constructor <;> intro ⟨h, m⟩ <;> exact ⟨h, by omega⟩)
  -- Helper: from a majority side (>= 5) and opposite side (>= 2), build two AFF5s with distinct sums
  have hbuild : ∀ (b : ℤ), (b = 0 ∨ b = 1) →
      5 ≤ (U.filter (fun u => u % 2 = b)).card →
      2 ≤ (U.filter (fun u => u % 2 ≠ b)).card →
      ∃ F1 F2 : Finset ℤ, F1 ⊆ U ∧ F2 ⊆ U ∧ F1.card = 5 ∧ F2.card = 5 ∧
        IsAFF F1 ∧ IsAFF F2 ∧ F1.sum id ≠ F2.sum id := by
    intro b hb h5 h2
    rcases Finset.exists_subset_card_eq h5 with ⟨P5, hP5sub, hP5c⟩
    rcases five_site_aff4_pair hP5c with ⟨K, _, hKP5, _, hKc, _, hKA, _, _, _⟩
    have hKP : K ⊆ U.filter (fun u => u % 2 = b) := Finset.Subset.trans hKP5 hP5sub
    have hKpar : ∀ x ∈ K, x % 2 = b := fun x hx => (Finset.mem_filter.mp (hKP hx)).2
    rcases Finset.one_lt_card.mp (by omega : 1 < (U.filter (fun u => u % 2 ≠ b)).card) with ⟨y1, hy1, y2, hy2, hne⟩
    have hy1U := (Finset.mem_filter.mp hy1).1; have hy1p := (Finset.mem_filter.mp hy1).2
    have hy2U := (Finset.mem_filter.mp hy2).1; have hy2p := (Finset.mem_filter.mp hy2).2
    have hy1nK : y1 ∉ K := fun h => hy1p (hKpar y1 h)
    have hy2nK : y2 ∉ K := fun h => hy2p (hKpar y2 h)
    refine ⟨insert y1 K, insert y2 K,
      Finset.insert_subset hy1U (Finset.Subset.trans hKP (Finset.filter_subset _ _)),
      Finset.insert_subset hy2U (Finset.Subset.trans hKP (Finset.filter_subset _ _)),
      by rw [Finset.card_insert_of_notMem hy1nK, hKc],
      by rw [Finset.card_insert_of_notMem hy2nK, hKc],
      isAFF_parity_insert hb hKpar hy1p hKA,
      isAFF_parity_insert hb hKpar hy2p hKA, ?_⟩
    rw [Finset.sum_insert hy1nK, Finset.sum_insert hy2nK]; simp only [id]; omega
  by_cases h05 : 5 ≤ U0.card
  · apply hbuild 0 (Or.inl rfl) h05
    have : U.filter (fun u => u % 2 ≠ 0) = U1 := by
      ext u; simp only [U1, Finset.mem_filter]; constructor <;> intro ⟨h, m⟩ <;> exact ⟨h, by omega⟩
    rw [this]; omega
  · apply hbuild 1 (Or.inr rfl) (by change 5 ≤ U1.card; omega)
    have : U.filter (fun u => u % 2 ≠ 1) = U0 := by
      ext u; simp only [U0, Finset.mem_filter]; constructor <;> intro ⟨h, m⟩ <;> exact ⟨h, by omega⟩
    rw [this]; omega

-- Helper: dispatch contradiction for p = 10..13 with q = 17 - p
private lemma dispatch_p10_13
    (hOdd8 : ∀ S : Finset ℤ, S.card = 8 → (∀ x ∈ S, 0 < x ∧ x % 2 = 1) →
      ∃ T ⊆ S, T.card = 5 ∧ IsDissoc T)
    {U W : Finset ℤ} {a : ℤ} (haodd : a % 2 = 1)
    (hp10 : 10 ≤ U.card) (hp13 : U.card ≤ 13) (hpq : U.card + W.card = 17)
    (hU_noAFF6 : ∀ T ⊆ U, T.card = 6 → ¬ IsAFF T)
    (hU0 : (U.filter (fun u => u % 2 = 0)).Nonempty)
    (hU1 : (U.filter (fun u => u % 2 = 1)).Nonempty)
    (hblock : ∀ F' ⊆ U, F'.card = 5 → IsAFF F' →
      ∀ t ∈ W, InP3 F' t ∨ t = -a - F'.sum id) : False := by
  have hcaps := normalized_target_caps hOdd8 haodd hU_noAFF6 hU0 hU1 hblock
  dsimp only at hcaps
  rcases hcaps with ⟨hU0le, hU1le, h50, h51, h60, h61, _, _, h70q, h71q, h60q, h61q⟩
  let U0 := U.filter (fun u => u % 2 = 0)
  let U1 := U.filter (fun u => u % 2 = 1)
  let W0 := W.filter (fun t => t % 2 = 0)
  let W1 := W.filter (fun t => t % 2 = 1)
  have hUsplit : U0.card + U1.card = U.card := by
    have hUeq : U0 ∪ U1 = U := by
      ext u; simp only [U0, U1, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro h; by_cases hm : u % 2 = 0; left; exact ⟨h, hm⟩; right; exact ⟨h, by omega⟩
    have hdisj : Disjoint U0 U1 := by
      rw [Finset.disjoint_left]; intro u h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hUeq]
  have hWsplit : W0.card + W1.card = W.card := by
    have hWeq : W0 ∪ W1 = W := by
      ext t; simp only [W0, W1, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro h; by_cases hm : t % 2 = 0; left; exact ⟨h, hm⟩; right; exact ⟨h, by omega⟩
    have hdisj : Disjoint W0 W1 := by
      rw [Finset.disjoint_left]; intro t h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hWeq]
  have hU0pos : 1 ≤ U0.card := Finset.card_pos.mpr hU0
  have hU1pos : 1 ≤ U1.card := Finset.card_pos.mpr hU1
  change U0.card ≤ 7 at hU0le
  change U1.card ≤ 7 at hU1le
  change U0.card = 5 → 2 ≤ U1.card → W0.card ≤ 3 at h50
  change U1.card = 5 → 2 ≤ U0.card → W1.card ≤ 3 at h51
  change 6 ≤ U0.card → 2 ≤ U1.card → W0.card = 0 at h60
  change 6 ≤ U1.card → 2 ≤ U0.card → W1.card = 0 at h61
  change U0.card = 7 → 1 ≤ U1.card → W1.card ≤ 5 at h70q
  change U1.card = 7 → 1 ≤ U0.card → W0.card ≤ 5 at h71q
  change U0.card = 6 → 2 ≤ U1.card → W1.card ≤ 6 at h60q
  change U1.card = 6 → 2 ≤ U0.card → W0.card ≤ 6 at h61q
  -- Case split on (U0.card, U1.card) with U0.card + U1.card ∈ {10,11,12,13} and both <= 7
  by_cases h07 : U0.card = 7
  · have hW0 : W0.card = 0 := h60 (by omega) (by omega)
    have hW1 : W1.card ≤ 5 := h70q h07 (by omega)
    by_cases h15 : 5 ≤ U1.card
    · by_cases h15eq : U1.card = 5
      · have hW1' : W1.card ≤ 3 := h51 h15eq (by omega); omega
      · have hW1' : W1.card = 0 := h61 (by omega) (by omega); omega
    · omega
  · by_cases h17 : U1.card = 7
    · have hW1 : W1.card = 0 := h61 (by omega) (by omega)
      have hW0 : W0.card ≤ 5 := h71q h17 (by omega)
      by_cases h05 : 5 ≤ U0.card
      · by_cases h05eq : U0.card = 5
        · have hW0' : W0.card ≤ 3 := h50 h05eq (by omega); omega
        · have hW0' : W0.card = 0 := h60 (by omega) (by omega); omega
      · omega
    · by_cases h06 : U0.card = 6
      · have hW0 : W0.card = 0 := h60 (by omega) (by omega)
        by_cases h16 : U1.card = 6
        · have hW1 : W1.card = 0 := h61 (by omega) (by omega); omega
        · by_cases h15 : U1.card = 5
          · have hW1 : W1.card ≤ 3 := h51 h15 (by omega); omega
          · have hW1 : W1.card ≤ 6 := h60q h06 (by omega); omega
      · by_cases h16 : U1.card = 6
        · have hW1 : W1.card = 0 := h61 (by omega) (by omega)
          by_cases h05 : U0.card = 5
          · have hW0 : W0.card ≤ 3 := h50 h05 (by omega); omega
          · have hW0 : W0.card ≤ 6 := h61q h16 (by omega); omega
        · -- Both <= 5, sum >= 10 => U0.card = 5 and U1.card = 5
          have h05 : U0.card = 5 := by omega
          have h15 : U1.card = 5 := by omega
          have hW0 : W0.card ≤ 3 := h50 h05 (by omega)
          have hW1 : W1.card ≤ 3 := h51 h15 (by omega)
          omega

-- Main theorem: Ordinary Odd17 from AFF14 and positive Odd8
private lemma main_p9_q8_v3_split
    (hOdd8 : ∀ S : Finset ℤ, S.card = 8 → (∀ x ∈ S, 0 < x ∧ x % 2 = 1) →
      ∃ T ⊆ S, T.card = 5 ∧
        ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)
    {X Y U W : Finset ℤ} {a : ℤ}
    (haodd : a % 2 = 1)
    (hUcard : U.card = X.card) (hU_noAFF6 : ∀ T ⊆ U, T.card = 6 → ¬ IsAFF T)
    (hU0 : (U.filter (fun u => u % 2 = 0)).Nonempty)
    (hU1 : (U.filter (fun u => u % 2 = 1)).Nonempty)
    (hWcard : W.card = Y.card)
    (hblock : ∀ F' ⊆ U, F'.card = 5 → IsAFF F' → ∀ t ∈ W, InP3 F' t ∨ t = -a - F'.sum id)
    (hXp9 : X.card = 9) (hYq8 : Y.card = 8) :
    (((U.filter (fun u => u % 2 = 0)).card = 5 ∧ (U.filter (fun u => u % 2 = 1)).card = 4) ∨
     ((U.filter (fun u => u % 2 = 0)).card = 4 ∧ (U.filter (fun u => u % 2 = 1)).card = 5)) ∧
    ((W.filter (fun t => t % 2 = 0)).card ≤ 3 ∨ (W.filter (fun t => t % 2 = 1)).card ≤ 3) := by
  have hcaps := normalized_target_caps hOdd8 haodd hU_noAFF6 hU0 hU1 hblock
  dsimp only at hcaps
  rcases hcaps with ⟨hU0le, hU1le, h50, h51, h60, h61, _, _, h70q, h71q, h60q, h61q⟩
  let U0 := U.filter (fun u => u % 2 = 0)
  let U1 := U.filter (fun u => u % 2 = 1)
  let W0 := W.filter (fun t => t % 2 = 0)
  let W1 := W.filter (fun t => t % 2 = 1)
  have hUsplit : U0.card + U1.card = 9 := by
    have hUeq : U0 ∪ U1 = U := by
      ext u; simp only [U0, U1, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro h; by_cases hm : u % 2 = 0; left; exact ⟨h, hm⟩; right; exact ⟨h, by omega⟩
    have hdisj : Disjoint U0 U1 := by
      rw [Finset.disjoint_left]; intro u h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hUeq, hUcard, hXp9]
  have hWsplit : W0.card + W1.card = 8 := by
    have hWeq : W0 ∪ W1 = W := by
      ext t; simp only [W0, W1, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro h; by_cases hm : t % 2 = 0; left; exact ⟨h, hm⟩; right; exact ⟨h, by omega⟩
    have hdisj : Disjoint W0 W1 := by
      rw [Finset.disjoint_left]; intro t h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hWeq, hWcard, hYq8]
  change U0.card ≤ 7 at hU0le
  change U1.card ≤ 7 at hU1le
  change U0.card = 5 → 2 ≤ U1.card → W0.card ≤ 3 at h50
  change U1.card = 5 → 2 ≤ U0.card → W1.card ≤ 3 at h51
  change 6 ≤ U0.card → 2 ≤ U1.card → W0.card = 0 at h60
  change 6 ≤ U1.card → 2 ≤ U0.card → W1.card = 0 at h61
  change U0.card = 7 → 1 ≤ U1.card → W1.card ≤ 5 at h70q
  change U1.card = 7 → 1 ≤ U0.card → W0.card ≤ 5 at h71q
  change U0.card = 6 → 2 ≤ U1.card → W1.card ≤ 6 at h60q
  change U1.card = 6 → 2 ≤ U0.card → W0.card ≤ 6 at h61q
  have hnot70 : U0.card ≠ 7 := by
    intro h; have hW0 : W0.card = 0 := h60 (by omega) (by omega); have hW1 : W1.card ≤ 5 := h70q h (by omega); omega
  have hnot71 : U1.card ≠ 7 := by
    intro h; have hW1 : W1.card = 0 := h61 (by omega) (by omega); have hW0 : W0.card ≤ 5 := h71q h (by omega); omega
  have hnot60 : U0.card ≠ 6 := by
    intro h; have hW0 : W0.card = 0 := h60 (by omega) (by omega); have hW1 : W1.card ≤ 6 := h60q h (by omega); omega
  have hnot61 : U1.card ≠ 6 := by
    intro h; have hW1 : W1.card = 0 := h61 (by omega) (by omega); have hW0 : W0.card ≤ 6 := h61q h (by omega); omega
  have hU54 : (U0.card = 5 ∧ U1.card = 4) ∨ (U0.card = 4 ∧ U1.card = 5) := by omega
  refine ⟨hU54, ?_⟩
  rcases hU54 with ⟨h05, h14⟩ | ⟨h04, h15⟩
  · left; exact h50 h05 (by omega)
  · right; exact h51 h15 (by omega)

private lemma main_p9_q8_v3_vY3
    (hOdd8 : ∀ S : Finset ℤ, S.card = 8 → (∀ x ∈ S, 0 < x ∧ x % 2 = 1) →
      ∃ T ⊆ S, T.card = 5 ∧
        ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)
    {S4 X Y U : Finset ℤ} {r a : ℤ}
    (hrodd : r % 2 = 1)
    (hXS4 : X ⊆ S4) (hYS4 : Y ⊆ S4)
    (hXmod : ∀ x ∈ X, x % 8 = r % 8) (hYmod : ∀ y ∈ Y, y % 8 = (r + 4) % 8)
    (hnoS4 : ∀ T ⊆ S4, T.card = 6 → ¬ IsDissoc T)
    (hXeq : X = U.image (fun u => a + (2 : ℤ) ^ 3 * u))
    (hU54 : ((U.filter (fun u => u % 2 = 0)).card = 5 ∧ (U.filter (fun u => u % 2 = 1)).card = 4) ∨
            ((U.filter (fun u => u % 2 = 0)).card = 4 ∧ (U.filter (fun u => u % 2 = 1)).card = 5))
    (hYq8 : Y.card = 8) :
    ((X.filter (fun x => x % 16 = a % 16)).card = (U.filter (fun u => u % 2 = 0)).card ∧
     (X.filter (fun x => x % 16 = (a + 8) % 16)).card = (U.filter (fun u => u % 2 = 1)).card) ∧
    ∃ b0 ∈ Y, b0 % 2 = 1 ∧ ∃ UY : Finset ℤ,
      UY.card = Y.card ∧ Y = UY.image (fun u => b0 + (2 : ℤ) ^ 3 * u) ∧
      0 ∈ UY ∧ ∃ u ∈ UY, u % 2 = 1 := by
  let U0 := U.filter (fun u => u % 2 = 0)
  let U1 := U.filter (fun u => u % 2 = 1)
  have hX_mod16_counts :
      (X.filter (fun x => x % 16 = a % 16)).card = U0.card ∧
      (X.filter (fun x => x % 16 = (a + 8) % 16)).card = U1.card := by
    have hmap0 : X.filter (fun x => x % 16 = a % 16) = U0.image (fun u => a + 8 * u) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, U0]
      rw [hXeq]; simp only [Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hm⟩; exact ⟨u, ⟨hu, by norm_num at hm; omega⟩, by norm_num⟩
      · rintro ⟨u, ⟨hu, hu0⟩, rfl⟩; exact ⟨⟨u, hu, by norm_num⟩, by omega⟩
    have hmap1 : X.filter (fun x => x % 16 = (a + 8) % 16) = U1.image (fun u => a + 8 * u) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, U1]
      rw [hXeq]; simp only [Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hm⟩; exact ⟨u, ⟨hu, by norm_num at hm; omega⟩, by norm_num⟩
      · rintro ⟨u, ⟨hu, hu1⟩, rfl⟩; exact ⟨⟨u, hu, by norm_num⟩, by omega⟩
    rw [hmap0, hmap1,
        Finset.card_image_of_injective _ (fun x y h => by omega),
        Finset.card_image_of_injective _ (fun x y h => by omega)]
    exact ⟨rfl, rfl⟩
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  rcases hYne with ⟨b0, hb0Y⟩
  have hb0odd : b0 % 2 = 1 := by have := hYmod b0 hb0Y; omega
  rcases first_varying_bit (by omega : 2 ≤ Y.card) b0 hb0Y with ⟨vY, UY, hUYcard, hvY_div, hYeq, h0UY, h1UY⟩
  have hvY_ge3 : 3 ≤ vY := by
    by_contra hlt
    have hvle : vY ≤ 2 := by omega
    have h8div : ∀ y ∈ Y, (8 : ℤ) ∣ (y - b0) := by
      intro y hy; have := hYmod y hy; have := hYmod b0 hb0Y
      exact Int.dvd_of_emod_eq_zero (by omega)
    rcases h1UY with ⟨u1, hu1, hu1o⟩
    have hy1 : b0 + (2 : ℤ) ^ vY * u1 ∈ Y := by rw [hYeq]; exact Finset.mem_image_of_mem _ hu1
    have h8 := h8div _ hy1
    have hsub : b0 + (2 : ℤ) ^ vY * u1 - b0 = (2 : ℤ) ^ vY * u1 := by ring
    rw [hsub] at h8
    interval_cases vY <;> simp at h8 <;> omega
  have hvY3 : vY = 3 := by
    by_contra hne3
    have hvY4 : 4 ≤ vY := by omega
    have h16Y : (16 : ℤ) ∣ (2 : ℤ) ^ vY := by
      have h1 : (2 : ℤ) ^ vY = (2 : ℤ) ^ 4 * (2 : ℤ) ^ (vY - 4) := by
        rw [← pow_add, Nat.add_sub_of_le hvY4]
      rw [h1]; exact ⟨(2 : ℤ) ^ (vY - 4), by norm_num⟩
    rcases aff8_of_odd8 hOdd8 (by omega : 8 ≤ Y.card) with ⟨G, hGY, hGc, hGa⟩
    have hG16 : ∀ y ∈ G, y % 16 = b0 % 16 := by
      intro y hy
      rcases hvY_div y (hGY hy) with ⟨k1, hk1⟩
      rcases h16Y with ⟨k2, hk2⟩
      have : y - b0 = 16 * (k2 * k1) := by rw [hk1, hk2]; ring
      omega
    have hGsum16 := sum_mod_eq (M := 16) (r := b0) (by norm_num) hG16
    rw [hGc] at hGsum16
    have hother_le1 : (X.filter (fun x => (-x) % 16 ≠ (3 * b0) % 16)).card ≤ 1 := by
      have hsub : X.filter (fun x => (-x) % 16 ≠ (3 * b0) % 16) ⊆ {G.sum id} := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxX, hxm⟩
        have hxNotG : x ∉ G := by intro h; have := hXmod x hxX; have := hYmod x (hGY h); omega
        have hnoDS : ¬ IsDissoc (insert x G) :=
          hnoS4 (insert x G) (Finset.insert_subset (hXS4 hxX) (Finset.Subset.trans hGY hYS4))
            (by rw [Finset.card_insert_of_notMem hxNotG, hGc])
        have hrm : (r + 4) % 2 = 1 := by omega
        have hxmod : x % 8 = ((r + 4) + 4) % 8 := by have := hXmod x hxX; omega
        rcases blocker_eq hrm (fun y hy => hYmod y (hGY hy)) hGc hGa hxmod hnoDS with hexc | ⟨u, hu, w, hw, hpeq⟩
        · exact Finset.mem_singleton.mpr (by omega)
        · exfalso
          have hu16 := hG16 u hu; have hw16 := hG16 w hw
          have h1 : (-x) % 16 = (G.sum id - u - w) % 16 := by rw [hpeq]
          omega
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have h40 : 4 ≤ (X.filter (fun x => x % 16 = a % 16)).card := by rw [hX_mod16_counts.1]; dsimp only [U0]; rcases hU54 with ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
    have h41 : 4 ≤ (X.filter (fun x => x % 16 = (a + 8) % 16)).card := by rw [hX_mod16_counts.2]; dsimp only [U1]; rcases hU54 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
    by_cases hm0 : (-a) % 16 ≠ (3 * b0) % 16
    · have hsub : X.filter (fun x => x % 16 = a % 16) ⊆ X.filter (fun x => (-x) % 16 ≠ (3 * b0) % 16) := by
        intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxX, hxm⟩
        exact Finset.mem_filter.mpr ⟨hxX, by omega⟩
      have := Finset.card_le_card hsub; omega
    · have hsub : X.filter (fun x => x % 16 = (a + 8) % 16) ⊆ X.filter (fun x => (-x) % 16 ≠ (3 * b0) % 16) := by
        intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxX, hxm⟩
        exact Finset.mem_filter.mpr ⟨hxX, by omega⟩
      have := Finset.card_le_card hsub; omega
  subst hvY3
  exact ⟨hX_mod16_counts, b0, hb0Y, hb0odd, UY, hUYcard, hYeq, h0UY, h1UY⟩

private lemma main_p9_q8_v3_rev
    (hOdd8 : ∀ S : Finset ℤ, S.card = 8 → (∀ x ∈ S, 0 < x ∧ x % 2 = 1) →
      ∃ T ⊆ S, T.card = 5 ∧
        ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)
    {S4 X Y U UY : Finset ℤ} {r a b0 : ℤ}
    (hrodd : r % 2 = 1) (haX : a ∈ X) (hb0Y : b0 ∈ Y) (hb0odd : b0 % 2 = 1)
    (hXS4 : X ⊆ S4) (hYS4 : Y ⊆ S4)
    (hXmod : ∀ x ∈ X, x % 8 = r % 8) (hYmod : ∀ y ∈ Y, y % 8 = (r + 4) % 8)
    (hnoS4 : ∀ T ⊆ S4, T.card = 6 → ¬ IsDissoc T)
    (hYdiv8 : ∀ y ∈ Y, (8 : ℤ) ∣ (-y - 3 * a))
    (hXp9eq : X.card = 9) (hYq8 : Y.card = 8)
    (hU54 : ((U.filter (fun u => u % 2 = 0)).card = 5 ∧ (U.filter (fun u => u % 2 = 1)).card = 4) ∨
            ((U.filter (fun u => u % 2 = 0)).card = 4 ∧ (U.filter (fun u => u % 2 = 1)).card = 5))
    (hW_small : ((Y.image (fun y => (-y - 3 * a) / 8)).filter (fun t => t % 2 = 0)).card ≤ 3 ∨
                ((Y.image (fun y => (-y - 3 * a) / 8)).filter (fun t => t % 2 = 1)).card ≤ 3)
    (hX_mod16_counts :
      (X.filter (fun x => x % 16 = a % 16)).card = (U.filter (fun u => u % 2 = 0)).card ∧
      (X.filter (fun x => x % 16 = (a + 8) % 16)).card = (U.filter (fun u => u % 2 = 1)).card)
    (hUYcard : UY.card = Y.card)
    (hYeq : Y = UY.image (fun u => b0 + (2 : ℤ) ^ 3 * u))
    (h0UY : 0 ∈ UY) (h1UY : ∃ u ∈ UY, u % 2 = 1) : False := by
  let W := Y.image (fun y => (-y - 3 * a) / 8)
  have hXdiv8 : ∀ x ∈ X, (8 : ℤ) ∣ (-x - 3 * b0) := by
    intro x hxX; have := hXmod x hxX; have := hYmod b0 hb0Y
    exact Int.dvd_of_emod_eq_zero (by omega)
  let WX := X.image (fun x => (-x - 3 * b0) / 8)
  have hWXcard : WX.card = 9 := by
    rw [Finset.card_image_of_injOn (fun x1 hx1 x2 hx2 heq => by
      have h1 := Int.mul_ediv_cancel' (hXdiv8 x1 hx1)
      have h2 := Int.mul_ediv_cancel' (hXdiv8 x2 hx2)
      rw [heq] at h1; omega), hXp9eq]
  have hWX_par :
      4 ≤ (WX.filter (fun t => t % 2 = 0)).card ∧
      4 ≤ (WX.filter (fun t => t % 2 = 1)).card := by
    have hpar_opp : ((-a - 3 * b0) / 8) % 2 ≠ ((-(a + 8) - 3 * b0) / 8) % 2 := by
      have h1 := Int.mul_ediv_cancel' (hXdiv8 a haX)
      omega
    have hinjX : Set.InjOn (fun x => (-x - 3 * b0) / 8) (X : Set ℤ) := by
      intro x1 hx1 x2 hx2 heq
      dsimp only at heq
      have h1 := Int.mul_ediv_cancel' (hXdiv8 x1 hx1)
      have h2 := Int.mul_ediv_cancel' (hXdiv8 x2 hx2)
      rw [heq] at h1; omega
    have hsub_c : ∀ (c : ℤ),
        (X.filter (fun x => x % 16 = c % 16)).card ≤
        (WX.filter (fun t => t % 2 = ((-c - 3 * b0) / 8) % 2)).card := by
      intro c
      have hsub : (X.filter (fun x => x % 16 = c % 16)).image (fun x => (-x - 3 * b0) / 8) ⊆
          WX.filter (fun t => t % 2 = ((-c - 3 * b0) / 8) % 2) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hxX, hxm⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxX, ?_⟩
        have h1 := Int.mul_ediv_cancel' (hXdiv8 x hxX)
        omega
      calc (X.filter (fun x => x % 16 = c % 16)).card
          = ((X.filter (fun x => x % 16 = c % 16)).image (fun x => (-x - 3 * b0) / 8)).card :=
            (Finset.card_image_of_injOn (hinjX.mono (Finset.filter_subset _ _))).symm
        _ ≤ (WX.filter (fun t => t % 2 = ((-c - 3 * b0) / 8) % 2)).card := Finset.card_le_card hsub
    have h40 : 4 ≤ (X.filter (fun x => x % 16 = a % 16)).card := by rw [hX_mod16_counts.1]; omega
    have h41 : 4 ≤ (X.filter (fun x => x % 16 = (a + 8) % 16)).card := by rw [hX_mod16_counts.2]; omega
    have hs0 := le_trans h40 (hsub_c a)
    have hs1 := le_trans h41 (hsub_c (a + 8))
    by_cases hp : ((-a - 3 * b0) / 8) % 2 = 0
    · have hp' : ((-(a + 8) - 3 * b0) / 8) % 2 = 1 := by omega
      rw [hp] at hs0; rw [hp'] at hs1; exact ⟨hs0, hs1⟩
    · have hp0 : ((-a - 3 * b0) / 8) % 2 = 1 := by omega
      have hp' : ((-(a + 8) - 3 * b0) / 8) % 2 = 0 := by omega
      rw [hp0] at hs0; rw [hp'] at hs1; exact ⟨hs1, hs0⟩
  have hUY_small :
      (UY.filter (fun u => u % 2 = 0)).card ≤ 3 ∨
      (UY.filter (fun u => u % 2 = 1)).card ≤ 3 := by
    have hpar_bij : ∀ (b : ℤ), (b = 0 ∨ b = 1) →
        (UY.filter (fun u => u % 2 = b)).card ≤
        (W.filter (fun t => t % 2 = (((-b0 - 3 * a) / 8) - b) % 2)).card := by
      intro b _
      let g : ℤ → ℤ := fun u => (-(b0 + 8 * u) - 3 * a) / 8
      have hsub : (UY.filter (fun u => u % 2 = b)).image g ⊆
          W.filter (fun t => t % 2 = (((-b0 - 3 * a) / 8) - b) % 2) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.mp hu with ⟨huUY, hum⟩
        have hyY : b0 + 8 * u ∈ Y := by rw [hYeq]; exact Finset.mem_image.mpr ⟨u, huUY, by norm_num⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hyY, ?_⟩
        have h1 := Int.mul_ediv_cancel' (hYdiv8 b0 hb0Y)
        have h2 := Int.mul_ediv_cancel' (hYdiv8 (b0 + 8 * u) hyY)
        dsimp [g] at h2 ⊢; omega
      have hginj : Function.Injective g := by
        intro u1 u2 heq
        have h1 := Int.mul_ediv_cancel' (hYdiv8 b0 hb0Y)
        dsimp [g] at heq; omega
      calc (UY.filter (fun u => u % 2 = b)).card
          = ((UY.filter (fun u => u % 2 = b)).image g).card :=
            (Finset.card_image_of_injective _ hginj).symm
        _ ≤ _ := Finset.card_le_card hsub
    have h0 := hpar_bij 0 (Or.inl rfl)
    have h1 := hpar_bij 1 (Or.inr rfl)
    by_cases hm : ((-b0 - 3 * a) / 8) % 2 = 0
    · have h0' : (((-b0 - 3 * a) / 8) - 0) % 2 = 0 := by omega
      have h1' : (((-b0 - 3 * a) / 8) - 1) % 2 = 1 := by omega
      rw [h0'] at h0; rw [h1'] at h1
      rcases hW_small with hw0 | hw1
      · left; exact le_trans h0 hw0
      · right; exact le_trans h1 hw1
    · have h0' : (((-b0 - 3 * a) / 8) - 0) % 2 = 1 := by omega
      have h1' : (((-b0 - 3 * a) / 8) - 1) % 2 = 0 := by omega
      rw [h0'] at h0; rw [h1'] at h1
      rcases hW_small with hw0 | hw1
      · right; exact le_trans h1 hw0
      · left; exact le_trans h0 hw1
  have hUY_noAFF6 : ∀ T ⊆ UY, T.card = 6 → ¬ IsAFF T := by
    intro T hTU hTc hTa
    let f : ℤ → ℤ := fun u => b0 + 8 * u
    have hTY : T.image f ⊆ Y := by
      rw [hYeq]; exact Finset.image_subset_image hTU |> fun h => by
        convert h using 1; ext z; simp [f]
    have hTc' : (T.image f).card = 6 := by
      rw [Finset.card_image_of_injective _ (fun x y hxy => by dsimp [f] at hxy; omega), hTc]
    have hTa' : IsAFF (T.image f) := by
      have : T.image f = T.image (fun u => 8 * u + b0) := by ext z; simp [f, add_comm]
      rw [this]; exact (isAFF_image_affine (m := 8) (c := b0) (by norm_num)).mpr hTa
    exact hnoS4 (T.image f) (Finset.Subset.trans hTY hYS4) hTc'
      (isDissoc_of_isAFF_mod8 (by omega) (fun y hy => hYmod y (hTY hy)) (by omega) hTa')
  have hUY0 : (UY.filter (fun u => u % 2 = 0)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨h0UY, by norm_num⟩⟩
  have hUY1 : (UY.filter (fun u => u % 2 = 1)).Nonempty := by
    rcases h1UY with ⟨u1, hu1, ho⟩; exact ⟨u1, Finset.mem_filter.mpr ⟨hu1, ho⟩⟩
  have hrev_block : ∀ F' ⊆ UY, F'.card = 5 → IsAFF F' →
      ∀ t ∈ WX, InP3 F' t ∨ t = -b0 - F'.sum id := by
    intro F' hF'U hF'c hF'a t htWX
    rcases Finset.mem_image.mp htWX with ⟨x, hxX, rfl⟩
    let f : ℤ → ℤ := fun u => b0 + 8 * u
    have hf_inj : Function.Injective f := fun x1 x2 hxy => by dsimp [f] at hxy; omega
    let F := F'.image f
    have hFY : F ⊆ Y := by
      rw [hYeq]; intro z hz; rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
      exact Finset.mem_image.mpr ⟨u, hF'U hu, by norm_num [f]⟩
    have hFc : F.card = 5 := by rw [Finset.card_image_of_injective _ hf_inj, hF'c]
    have hFa : IsAFF F := by
      have : F = F'.image (fun u => 8 * u + b0) := by ext z; simp [F, f, add_comm]
      rw [this]; exact (isAFF_image_affine (m := 8) (c := b0) (by norm_num)).mpr hF'a
    have hxNotF : x ∉ F := by intro h; have := hXmod x hxX; have := hYmod x (hFY h); omega
    have hnoDS : ¬ IsDissoc (insert x F) :=
      hnoS4 (insert x F) (Finset.insert_subset (hXS4 hxX) (Finset.Subset.trans hFY hYS4))
        (by rw [Finset.card_insert_of_notMem hxNotF, hFc])
    have hFsum : F.sum id = 5 * b0 + 8 * F'.sum id := by
      rw [Finset.sum_image (fun x1 _ x2 _ h => hf_inj h)]
      simp only [f, id_eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hF'c]; rw [← Finset.mul_sum]
      ring
    have hrm : (r + 4) % 2 = 1 := by omega
    have hxmod : x % 8 = ((r + 4) + 4) % 8 := by have := hXmod x hxX; omega
    have hmul := Int.mul_ediv_cancel' (hXdiv8 x hxX)
    rcases blocker_eq hrm (fun y hy => hYmod y (hFY hy)) hFc hFa hxmod hnoDS with hexc | ⟨u1, hu1, u2, hu2, hpeq⟩
    · right; rw [hFsum] at hexc; omega
    · left
      rcases Finset.mem_image.mp hu1 with ⟨u, huF', rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨w, hwF', rfl⟩
      refine ⟨u, huF', w, hwF', ?_⟩
      rw [hFsum] at hpeq; dsimp [f] at hpeq; omega
  have hrcaps := normalized_target_caps hOdd8 hb0odd hUY_noAFF6 hUY0 hUY1 hrev_block
  dsimp only at hrcaps
  rcases hrcaps with ⟨hUY0le, hUY1le, hr50, hr51, hr60, hr61, hr70p, hr71p, hr70q, hr71q, _, _⟩
  let UY0 := UY.filter (fun u => u % 2 = 0)
  let UY1 := UY.filter (fun u => u % 2 = 1)
  let WX0 := WX.filter (fun t => t % 2 = 0)
  let WX1 := WX.filter (fun t => t % 2 = 1)
  have hUYsplit : UY0.card + UY1.card = 8 := by
    have hUeq : UY0 ∪ UY1 = UY := by
      ext u; simp only [UY0, UY1, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro h; by_cases hm : u % 2 = 0; left; exact ⟨h, hm⟩; right; exact ⟨h, by omega⟩
    have hdisj : Disjoint UY0 UY1 := by
      rw [Finset.disjoint_left]; intro u h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hUeq, hUYcard, hYq8]
  have hWXsplit : WX0.card + WX1.card = 9 := by
    have hWeq : WX0 ∪ WX1 = WX := by
      ext t; simp only [WX0, WX1, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro h; by_cases hm : t % 2 = 0; left; exact ⟨h, hm⟩; right; exact ⟨h, by omega⟩
    have hdisj : Disjoint WX0 WX1 := by
      rw [Finset.disjoint_left]; intro t h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hWeq, hWXcard]
  have hUY0pos : 1 ≤ UY0.card := Finset.card_pos.mpr hUY0
  have hUY1pos : 1 ≤ UY1.card := Finset.card_pos.mpr hUY1
  change UY0.card ≤ 7 at hUY0le
  change UY1.card ≤ 7 at hUY1le
  change 4 ≤ WX0.card ∧ 4 ≤ WX1.card at hWX_par
  change UY0.card ≤ 3 ∨ UY1.card ≤ 3 at hUY_small
  change UY0.card = 5 → 2 ≤ UY1.card → WX0.card ≤ 3 at hr50
  change UY1.card = 5 → 2 ≤ UY0.card → WX1.card ≤ 3 at hr51
  change 6 ≤ UY0.card → 2 ≤ UY1.card → WX0.card = 0 at hr60
  change 6 ≤ UY1.card → 2 ≤ UY0.card → WX1.card = 0 at hr61
  change UY0.card = 7 → 1 ≤ UY1.card → WX0.card ≤ 2 at hr70p
  change UY1.card = 7 → 1 ≤ UY0.card → WX1.card ≤ 2 at hr71p
  change UY0.card = 7 → 1 ≤ UY1.card → WX1.card ≤ 5 at hr70q
  change UY1.card = 7 → 1 ≤ UY0.card → WX0.card ≤ 5 at hr71q
  by_cases h07 : UY0.card = 7
  · have hW0 : WX0.card ≤ 2 := hr70p h07 (by omega); have hW1 : WX1.card ≤ 5 := hr70q h07 (by omega); omega
  · by_cases h17 : UY1.card = 7
    · have hW1 : WX1.card ≤ 2 := hr71p h17 (by omega); have hW0 : WX0.card ≤ 5 := hr71q h17 (by omega); omega
    · by_cases h06 : UY0.card = 6
      · have hW0 : WX0.card = 0 := hr60 (by omega) (by omega); omega
      · by_cases h16 : UY1.card = 6
        · have hW1 : WX1.card = 0 := hr61 (by omega) (by omega); omega
        · by_cases h05 : UY0.card = 5
          · have hW0 : WX0.card ≤ 3 := hr50 h05 (by omega); omega
          · have h15 : UY1.card = 5 := by omega
            have hW1 : WX1.card ≤ 3 := hr51 h15 (by omega); omega

private lemma main_p9_q8_v3
    (hOdd8 : ∀ S : Finset ℤ, S.card = 8 → (∀ x ∈ S, 0 < x ∧ x % 2 = 1) →
      ∃ T ⊆ S, T.card = 5 ∧
        ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)
    {S4 X Y U W : Finset ℤ} {r a : ℤ}
    (hrodd : r % 2 = 1) (haodd : a % 2 = 1) (haX : a ∈ X)
    (hXS4 : X ⊆ S4) (hYS4 : Y ⊆ S4)
    (hXmod : ∀ x ∈ X, x % 8 = r % 8) (hYmod : ∀ y ∈ Y, y % 8 = (r + 4) % 8)
    (hnoS4 : ∀ T ⊆ S4, T.card = 6 → ¬ IsDissoc T)
    (hXeq : X = U.image (fun u => a + (2 : ℤ) ^ 3 * u))
    (hUcard : U.card = X.card) (hU_noAFF6 : ∀ T ⊆ U, T.card = 6 → ¬ IsAFF T)
    (hU0 : (U.filter (fun u => u % 2 = 0)).Nonempty)
    (hU1 : (U.filter (fun u => u % 2 = 1)).Nonempty)
    (hYdiv8 : ∀ y ∈ Y, (8 : ℤ) ∣ (-y - 3 * a))
    (hWeq_def : W = Y.image (fun y => (-y - 3 * a) / 8))
    (hWcard : W.card = Y.card)
    (hblock : ∀ F' ⊆ U, F'.card = 5 → IsAFF F' → ∀ t ∈ W, InP3 F' t ∨ t = -a - F'.sum id)
    (hXp9 : X.card = 9) (hYq8_in : Y.card = 8) : False := by
  subst hWeq_def
  obtain ⟨hU54, hW_small⟩ :=
    main_p9_q8_v3_split hOdd8 haodd hUcard hU_noAFF6 hU0 hU1 hWcard hblock hXp9 hYq8_in
  obtain ⟨hX_mod16_counts, b0, hb0Y, hb0odd, UY, hUYcard, hYeq, h0UY, h1UY⟩ :=
    main_p9_q8_v3_vY3 hOdd8 hrodd hXS4 hYS4 hXmod hYmod hnoS4 hXeq hU54 hYq8_in
  exact main_p9_q8_v3_rev hOdd8 hrodd haX hb0Y hb0odd hXS4 hYS4 hXmod hYmod hnoS4 hYdiv8
    hXp9 hYq8_in hU54 hW_small hX_mod16_counts hUYcard hYeq h0UY h1UY


theorem main
    (hAFF14 : ∀ S : Finset ℤ, S.card = 14 →
      ∃ T ⊆ S, T.card = 6 ∧
        ∀ A ⊆ T, ∀ B ⊆ T, A.card = B.card → A.sum id = B.sum id → A = B)
    (hOdd8 : ∀ S : Finset ℤ, S.card = 8 → (∀ x ∈ S, 0 < x ∧ x % 2 = 1) →
      ∃ T ⊆ S, T.card = 5 ∧
        ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B) :
    ∀ S : Finset ℤ, S.card = 17 → (∀ x ∈ S, 0 < x ∧ x % 2 = 1) →
      ∃ T ⊆ S, T.card = 6 ∧
        ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B := by
  intro S hScard hSposodd
  by_contra hnoS
  -- Orient S into 1 mod 4
  let S4 := S.image orient4
  have hSpos : ∀ x ∈ S, 0 < x := fun x hx => (hSposodd x hx).1
  have hS4card : S4.card = 17 := by
    rw [Finset.card_image_of_injOn (orient4_injOn hSpos), hScard]
  have hS4mod4 : ∀ z ∈ S4, z % 4 = 1 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact orient4_mod4 (hSposodd x hx).2
  have hnoS4 : ∀ T ⊆ S4, T.card = 6 → ¬ IsDissoc T := by
    intro T hTsub hTc hTd
    rw [Finset.subset_image_iff] at hTsub
    rcases hTsub with ⟨T0, hT0sub, rfl⟩
    have hT0c : T0.card = 6 := by
      rw [Finset.card_image_of_injOn ((orient4_injOn hSpos).mono hT0sub)] at hTc; exact hTc
    have hT0d : IsDissoc T0 := isDissoc_of_orient4 (fun x hx => hSpos x (hT0sub hx)) hTd
    exact hnoS ⟨T0, hT0sub, hT0c, hT0d⟩
  -- Split S4 into mod-8 classes 1 and 5
  let C1 := S4.filter (fun z => z % 8 = 1)
  let C5 := S4.filter (fun z => z % 8 = 5)
  have hCsplit : C1.card + C5.card = 17 := by
    have hU : C1 ∪ C5 = S4 := by
      ext z; simp only [C1, C5, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro h; have := hS4mod4 z h; by_cases h1 : z % 8 = 1; left; exact ⟨h, h1⟩; right; exact ⟨h, by omega⟩
    have hdisj : Disjoint C1 C5 := by
      rw [Finset.disjoint_left]; intro z h1 h5
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h5).2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hU, hS4card]
  -- Neither class can reach 14 (by AFF14 + mod-8 rule)
  have hno14 : ∀ (C : Finset ℤ) (r : ℤ), C ⊆ S4 → r % 2 = 1 → (∀ x ∈ C, x % 8 = r % 8) → C.card ≤ 13 := by
    intro C r hCS4 hr hCmod
    by_contra hgt
    rcases Finset.exists_subset_card_eq (by omega : 14 ≤ C.card) with ⟨C14, hC14s, hC14c⟩
    rcases hAFF14 C14 hC14c with ⟨T, hTs, hTc, hTa⟩
    exact hnoS4 T (Finset.Subset.trans (Finset.Subset.trans hTs hC14s) hCS4) hTc
      (isDissoc_of_isAFF_mod8 hr (fun x hx => hCmod x (hC14s (hTs hx))) (by omega) hTa)
  -- Choose X = larger class, Y = smaller class, with r ∈ {1, 5}
  suffices hmain_XY : ∀ (X Y : Finset ℤ) (r : ℤ),
      X ⊆ S4 → Y ⊆ S4 → (r = 1 ∨ r = 5) →
      (∀ x ∈ X, x % 8 = r % 8) → (∀ y ∈ Y, y % 8 = (r + 4) % 8) →
      9 ≤ X.card → X.card ≤ 13 → X.card + Y.card = 17 → False by
    by_cases hle : C5.card ≤ C1.card
    · exact hmain_XY C1 C5 1 (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Or.inl rfl)
        (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
        (fun y hy => by have := (Finset.mem_filter.mp hy).2; omega)
        (by omega) (hno14 C1 1 (Finset.filter_subset _ _) (by norm_num) (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega))
        hCsplit
    · exact hmain_XY C5 C1 5 (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Or.inr rfl)
        (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
        (fun y hy => by have := (Finset.mem_filter.mp hy).2; omega)
        (by omega) (hno14 C5 5 (Finset.filter_subset _ _) (by norm_num) (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega))
        (by omega)
  intro X Y r hXS4 hYS4 hr hXmod hYmod hXp9 hXp13 hXY17
  have hrodd : r % 2 = 1 := by rcases hr with rfl | rfl <;> norm_num
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  rcases hXne with ⟨a, haX⟩
  have haodd : a % 2 = 1 := by have := hXmod a haX; omega
  rcases first_varying_bit (by omega : 2 ≤ X.card) a haX with ⟨v, U, hUcard, hv_div, hXeq, h0U, h1U⟩
  have hv_ge3 : 3 ≤ v := by
    by_contra hlt
    have hvle : v ≤ 2 := by omega
    have h8div : ∀ x ∈ X, (8 : ℤ) ∣ (x - a) := by
      intro x hx
      have h1 := hXmod x hx; have h2 := hXmod a haX
      exact Int.dvd_of_emod_eq_zero (by omega)
    rcases h1U with ⟨u1, hu1U, hu1odd⟩
    have hx1X : a + (2 : ℤ) ^ v * u1 ∈ X := by
      rw [hXeq]; exact Finset.mem_image_of_mem _ hu1U
    have h8 := h8div _ hx1X
    have hsub : a + (2 : ℤ) ^ v * u1 - a = (2 : ℤ) ^ v * u1 := by ring
    rw [hsub] at h8
    interval_cases v <;> simp at h8 <;> omega
  have hpow_ne : (2 : ℤ) ^ v ≠ 0 := by positivity
  have hU_noAFF6 : ∀ T ⊆ U, T.card = 6 → ¬ IsAFF T := by
    intro T hTU hTc hTa
    let f : ℤ → ℤ := fun u => a + (2 : ℤ) ^ v * u
    have hf_eq : T.image f = T.image (fun u => (2 : ℤ) ^ v * u + a) := by
      ext z; simp only [f, Finset.mem_image, add_comm]
    have hTX : T.image f ⊆ X := by
      rw [hXeq]; exact Finset.image_subset_image hTU
    have hTc' : (T.image f).card = 6 := by
      rw [Finset.card_image_of_injective _ (fun x y hxy => by
        dsimp [f] at hxy; exact mul_left_cancel₀ hpow_ne (by omega)), hTc]
    have hTa' : IsAFF (T.image f) := by
      rw [hf_eq]; exact (isAFF_image_affine hpow_ne).mpr hTa
    exact hnoS4 (T.image f) (Finset.Subset.trans hTX hXS4) hTc'
      (isDissoc_of_isAFF_mod8 hrodd (fun x hx => hXmod x (hTX hx)) (by omega) hTa')
  have hU0 : (U.filter (fun u => u % 2 = 0)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨h0U, by norm_num⟩⟩
  have hU1 : (U.filter (fun u => u % 2 = 1)).Nonempty := by
    rcases h1U with ⟨u1, hu1, ho⟩; exact ⟨u1, Finset.mem_filter.mpr ⟨hu1, ho⟩⟩
  -- Helper: lift AFF5 F' ⊆ U to F ⊆ X and apply blocker_eq
  have hlift_block : ∀ F' ⊆ U, F'.card = 5 → IsAFF F' → ∀ y ∈ Y,
      (-y = -(5 * a + (2 : ℤ) ^ v * F'.sum id)) ∨
      (∃ u ∈ F', ∃ w ∈ F', -y = 3 * a + (2 : ℤ) ^ v * (F'.sum id - u - w)) := by
    intro F' hF'U hF'c hF'a y hyY
    let f : ℤ → ℤ := fun u => a + (2 : ℤ) ^ v * u
    have hf_inj : Function.Injective f := fun x1 x2 hxy => by
      dsimp [f] at hxy; exact mul_left_cancel₀ hpow_ne (by omega)
    let F := F'.image f
    have hFX : F ⊆ X := by rw [hXeq]; exact Finset.image_subset_image hF'U
    have hFc : F.card = 5 := by rw [Finset.card_image_of_injective _ hf_inj, hF'c]
    have hFa : IsAFF F := by
      have : F = F'.image (fun u => (2 : ℤ) ^ v * u + a) := by
        ext z; simp only [F, f, Finset.mem_image, add_comm]
      rw [this]; exact (isAFF_image_affine hpow_ne).mpr hF'a
    have hyNotF : y ∉ F := by intro h; have := hXmod y (hFX h); have := hYmod y hyY; omega
    have hnoDS : ¬ IsDissoc (insert y F) :=
      hnoS4 (insert y F) (Finset.insert_subset (hYS4 hyY) (Finset.Subset.trans hFX hXS4))
        (by rw [Finset.card_insert_of_notMem hyNotF, hFc])
    have hFsum : F.sum id = 5 * a + (2 : ℤ) ^ v * F'.sum id := by
      rw [Finset.sum_image (fun x _ z _ h => hf_inj h)]
      simp only [f, id, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hF'c]; rw [← Finset.mul_sum]
      ring
    rcases blocker_eq hrodd (fun x hx => hXmod x (hFX hx)) hFc hFa (hYmod y hyY) hnoDS with hexc | ⟨u1, hu1, u2, hu2, hpeq⟩
    · left; rw [hFsum] at hexc; exact hexc
    · right
      rcases Finset.mem_image.mp hu1 with ⟨u, huF', rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨w, hwF', rfl⟩
      refine ⟨u, huF', w, hwF', ?_⟩
      rw [hFsum] at hpeq
      dsimp [f] at hpeq
      linarith
  -- Split v >= 4 vs v = 3
  by_cases hv4 : 4 ≤ v
  · -- v >= 4: every y ∈ Y has -y ≡ 3a (mod 16), and (-y - 3a) divisible by 2^v
    have h16div : (16 : ℤ) ∣ (2 : ℤ) ^ v := by
      have h1 : (2 : ℤ) ^ v = (2 : ℤ) ^ 4 * (2 : ℤ) ^ (v - 4) := by
        rw [← pow_add, Nat.add_sub_of_le hv4]
      rw [h1]; exact ⟨(2 : ℤ) ^ (v - 4), by norm_num⟩
    rcases two_aff5_distinct_sums hOdd8 (by omega : 9 ≤ U.card) hU_noAFF6 hU0 hU1 with
      ⟨F1, F2, hF1U, hF2U, hF1c, hF2c, hF1a, hF2a, hFsum_ne⟩
    have hY_ord : ∀ y ∈ Y, (-y) % 16 = (3 * a) % 16 ∧ (2 : ℤ) ^ v ∣ (-y - 3 * a) := by
      intro y hyY
      have h1 := hlift_block F1 hF1U hF1c hF1a y hyY
      have h2 := hlift_block F2 hF2U hF2c hF2a y hyY
      rcases h1 with he1 | ⟨u, _, w, _, hp1⟩
      · rcases h2 with he2 | ⟨u, _, w, _, hp2⟩
        · exfalso
          have : (2 : ℤ) ^ v * F1.sum id = (2 : ℤ) ^ v * F2.sum id := by omega
          exact hFsum_ne (mul_left_cancel₀ hpow_ne this)
        · exfalso
          rcases h16div with ⟨k, hk⟩
          rw [hk] at he1 hp2
          have h8a : 8 * a = 16 * (k * (-F1.sum id - (F2.sum id - u - w))) := by linarith
          omega
      · refine ⟨?_, ⟨F1.sum id - u - w, by linarith⟩⟩
        rcases h16div with ⟨k, hk⟩
        rw [hk] at hp1
        have h16m : -y = 3 * a + 16 * (k * (F1.sum id - u - w)) := by linarith
        omega
    by_cases hp9 : X.card = 9
    · -- p = 9, q = 8: Y has an AFF5 G, all of Y is ≡ -3a (mod 16), so P3(G) ≡ -9a (mod 16),
      -- while all -x (x ∈ X) are ≡ -a (mod 16) ≠ -9a (mod 16), forcing X.card <= 1!
      have hYq8 : Y.card = 8 := by omega
      rcases aff8_of_odd8 hOdd8 (by omega : 8 ≤ Y.card) with ⟨G, hGY, hGc, hGa⟩
      have hGmod : ∀ y ∈ G, y % 8 = (r + 4) % 8 := fun y hy => hYmod y (hGY hy)
      have hG16 : ∀ y ∈ G, y % 16 = (-3 * a) % 16 := by
        intro y hy
        have h1 := (hY_ord y (hGY hy)).1
        omega
      have hX_const : ∀ x ∈ X, -x = -G.sum id := by
        intro x hxX
        have hxNotG : x ∉ G := by intro h; have := hXmod x hxX; have := hGmod x h; omega
        have hnoDS : ¬ IsDissoc (insert x G) :=
          hnoS4 (insert x G) (Finset.insert_subset (hXS4 hxX) (Finset.Subset.trans hGY hYS4))
            (by rw [Finset.card_insert_of_notMem hxNotG, hGc])
        have hrm : (r + 4) % 2 = 1 := by omega
        have hxmod : x % 8 = ((r + 4) + 4) % 8 := by have := hXmod x hxX; omega
        rcases blocker_eq hrm hGmod hGc hGa hxmod hnoDS with hexc | ⟨u, hu, w, hw, hpeq⟩
        · exact hexc
        · exfalso
          have hGsum16 := sum_mod_eq (M := 16) (r := -3 * a) (by norm_num) hG16
          rw [hGc] at hGsum16
          have hu16 := hG16 u hu
          have hw16 := hG16 w hw
          have hx16 : x % 16 = a % 16 := by
            rcases hv_div x hxX with ⟨k1, hk1⟩
            rcases h16div with ⟨k2, hk2⟩
            have : x - a = 16 * (k2 * k1) := by rw [hk1, hk2]; ring
            omega
          have h1 : (-x) % 16 = (G.sum id - u - w) % 16 := by rw [hpeq]
          omega
      have hXle1 : X.card ≤ 1 := by
        have hsub : X ⊆ {G.sum id} := fun x hx => Finset.mem_singleton.mpr (by have := hX_const x hx; omega)
        exact le_trans (Finset.card_le_card hsub) (by simp)
      omega
    · -- p = 10..13, v >= 4: normalize W = Y.image (fun y => (-y - 3*a) / 2^v)
      let W := Y.image (fun y => (-y - 3 * a) / (2 : ℤ) ^ v)
      have hWcard : W.card = Y.card := by
        apply Finset.card_image_of_injOn
        intro y1 hy1 y2 hy2 heq
        dsimp only at heq
        have h1 := Int.mul_ediv_cancel' (hY_ord y1 hy1).2
        have h2 := Int.mul_ediv_cancel' (hY_ord y2 hy2).2
        rw [heq] at h1; omega
      have hblock : ∀ F' ⊆ U, F'.card = 5 → IsAFF F' →
          ∀ t ∈ W, InP3 F' t ∨ t = -a - F'.sum id := by
        intro F' hF'U hF'c hF'a t htW
        rcases Finset.mem_image.mp htW with ⟨y, hyY, rfl⟩
        rcases hlift_block F' hF'U hF'c hF'a y hyY with hexc | ⟨u, hu, w, hw, hpeq⟩
        · exfalso
          have h1 := (hY_ord y hyY).1
          rcases h16div with ⟨k, hk⟩
          rw [hk] at hexc
          have h2 : -y = -5 * a - 16 * (k * F'.sum id) := by linarith
          omega
        · left
          refine ⟨u, hu, w, hw, ?_⟩
          have h1 := Int.mul_ediv_cancel' (hY_ord y hyY).2
          have h2 : (2 : ℤ) ^ v * ((-y - 3 * a) / (2 : ℤ) ^ v) = (2 : ℤ) ^ v * (F'.sum id - u - w) := by
            linarith
          exact mul_left_cancel₀ hpow_ne h2
      exact dispatch_p10_13 hOdd8 haodd (by omega) (by omega) (by omega) hU_noAFF6 hU0 hU1 hblock
  · -- v = 3!
    have hv3 : v = 3 := by omega
    subst hv3
    -- Map Y injectively to W = Y.image (fun y => (-y - 3*a) / 8)
    have hYdiv8 : ∀ y ∈ Y, (8 : ℤ) ∣ (-y - 3 * a) := by
      intro y hyY
      have h1 := hYmod y hyY
      have h2 := hXmod a haX
      exact Int.dvd_of_emod_eq_zero (by omega)
    let W := Y.image (fun y => (-y - 3 * a) / 8)
    have hWcard : W.card = Y.card := by
      apply Finset.card_image_of_injOn
      intro y1 hy1 y2 hy2 heq
      dsimp only at heq
      have h1 := Int.mul_ediv_cancel' (hYdiv8 y1 hy1)
      have h2 := Int.mul_ediv_cancel' (hYdiv8 y2 hy2)
      rw [heq] at h1; omega
    have hblock : ∀ F' ⊆ U, F'.card = 5 → IsAFF F' →
        ∀ t ∈ W, InP3 F' t ∨ t = -a - F'.sum id := by
      intro F' hF'U hF'c hF'a t htW
      rcases Finset.mem_image.mp htW with ⟨y, hyY, rfl⟩
      have hmul := Int.mul_ediv_cancel' (hYdiv8 y hyY)
      rcases hlift_block F' hF'U hF'c hF'a y hyY with hexc | ⟨u, hu, w, hw, hpeq⟩
      · right; simp only [id_eq] at hexc ⊢; norm_num at hexc; omega
      · left; refine ⟨u, hu, w, hw, ?_⟩; simp only [id_eq] at hpeq ⊢; norm_num at hpeq; omega
    by_cases hp10 : 10 ≤ X.card
    · exact dispatch_p10_13 hOdd8 haodd (by omega) (by omega) (by omega) hU_noAFF6 hU0 hU1 hblock
    · -- p = 9, q = 8, v = 3!
      exact main_p9_q8_v3 hOdd8 hrodd haodd haX hXS4 hYS4 hXmod hYmod hnoS4 hXeq hUcard hU_noAFF6 hU0 hU1 hYdiv8 rfl hWcard hblock (by omega) (by omega)

-- Exact >=17 corollary matching archive_bbb789af811a4c19b7ff4984e3d3684c
theorem main_ge17
    (hAFF14 : ∀ S : Finset ℤ, S.card = 14 →
      ∃ T ⊆ S, T.card = 6 ∧
        ∀ A ⊆ T, ∀ B ⊆ T, A.card = B.card → A.sum id = B.sum id → A = B)
    (hOdd8 : ∀ S : Finset ℤ, S.card = 8 → (∀ x ∈ S, 0 < x ∧ x % 2 = 1) →
      ∃ T ⊆ S, T.card = 5 ∧
        ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B) :
    ∀ S : Finset ℤ, 17 ≤ S.card → (∀ x ∈ S, 0 < x ∧ x % 2 = 1) →
      ∃ T ⊆ S, T.card = 6 ∧
        ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B := by
  intro S hS hodd
  rcases Finset.exists_subset_card_eq hS with ⟨S17, hS17sub, hS17c⟩
  rcases main hAFF14 hOdd8 S17 hS17c (fun x hx => hodd x (hS17sub hx)) with ⟨T, hTS17, hTc, hTds⟩
  exact ⟨T, Finset.Subset.trans hTS17 hS17sub, hTc, hTds⟩

end Odd17FromAFF14Odd8
