import Mathlib
import HubDep_07636677505c9d61f0a11c72be06cc2080afdc763b12409317848728d54e19ac
import HubDep_4f62b6f3a81b2695b12e898ebcff6d8e5215d7d749268d5153466dd0dd70b002

-- The only use of an integer model is to extract an affine-free subset.
-- All ratio inequalities, including the extremal equality case, stay in ℝ.
private theorem affine_integer_tie (S : Finset ℤ) (hfree : AffineFree S)
    (A B : Finset ℤ) (hA : A ⊆ S) (hB : B ⊆ S)
    (hcard : A.card = B.card) (hsum : A.sum id = B.sum id) : A = B := by
  classical
  let w : ℤ → ℤ := fun x => (if x∈A then 1 else 0) - (if x∈B then 1 else 0)
  have hw : ∀ x ∈ S, w x = -1 ∨ w x = 0 ∨ w x = 1 := by
    intro x hx
    dsimp [w]
    split_ifs <;> omega
  have hfilterA : S.filter (fun x => x∈A) = A := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hA h,h⟩
  have hfilterB : S.filter (fun x => x∈B) = B := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hB h,h⟩
  have hsumw : (∑ x ∈ S, w x*x) = 0 := by
    calc
      (∑ x ∈ S, w x*x) = (∑ x ∈ S, if x∈A then x else 0) -
          (∑ x ∈ S, if x∈B then x else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        dsimp [w]
        split_ifs <;> simp
      _ = A.sum id - B.sum id := by
        rw [← Finset.sum_filter,← Finset.sum_filter,hfilterA,hfilterB]
        rfl
      _ = 0 := by omega
  have hweight : (∑ x ∈ S, w x) = 0 := by
    dsimp [w]
    rw [Finset.sum_sub_distrib,← Finset.sum_filter,← Finset.sum_filter,hfilterA,hfilterB]
    simp [hcard]
  have hz := hfree w hw hweight hsumw
  ext x
  constructor
  · intro hx
    have hh := hz x (hA hx)
    by_contra hb
    simp [w,hx,hb] at hh
  · intro hx
    have hh := hz x (hB hx)
    by_contra ha
    simp [w,hx,ha] at hh


theorem affine_eight_propagation_real (P : Finset ℝ) (t : ℕ)
    (ht : 5 ≤ t) (hp : ∀ x ∈ P, 0 < x) (hc : 7*2^(t-5) < P.card) :
    ∃ S : Finset ℝ, S ⊆ P ∧ S.card = t ∧
      ∀ A B : Finset ℝ, A ⊆ S → B ⊆ S → A.card = B.card → A.sum id = B.sum id → A = B := by
  classical
  let xs := P.toList
  have hxP : ∀ x ∈ P, x ∈ xs := by intro x hx; simpa [xs] using hx
  have hxpos : ∀ x ∈ xs, 0 < x := by
    intro x hx
    exact hp x (by simpa [xs] using hx)
  obtain ⟨f,D,hD,g,hgp,hgm,hg⟩ := positive_integer_linear_model xs hxpos
  have hi : Set.InjOn g ↑P := by
    intro x hx y hy heq
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim ((ne_of_lt (hgm x (hxP x hx) y (hxP y hy) h)) heq)
    · exact h
    · exact False.elim ((ne_of_lt (hgm y (hxP y hy) x (hxP x hx) h)) heq.symm)
  let X := P.image g
  have hX : 7*2^(t-5) < X.card := by
    change 7*2^(t-5) < (P.image g).card
    rw [Finset.card_image_of_injOn hi]
    exact hc
  have hbp : ∀ z∈X, 0 ≤ z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact (hgp x (hxP x hx)).le
  obtain ⟨T,hTX,hTc,hTf⟩ := affine_eight_propagation X (t-5) hbp hX
  let S := P.filter (fun x => g x ∈ T)
  have hSP : S ⊆ P := Finset.filter_subset _ _
  have hST : ∀ x ∈ S, g x ∈ T := fun _ h => (Finset.mem_filter.mp h).2
  have hSI : Set.InjOn g ↑S := fun x hx y hy h => hi (hSP hx) (hSP hy) h
  have hIm : S.image g = T := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact hST x hx
    · intro hz
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hTX hz)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,by rwa [he]⟩,he⟩
  have hcard : S.card = T.card := by rw [← hIm,Finset.card_image_of_injOn hSI]
  refine ⟨S,hSP,hcard.trans (hTc.trans (by omega)),?_⟩
  intro A B hA hB hcAB hs
  have hAi : Set.InjOn g ↑A := fun x hx y hy h => hSI (hA hx) (hA hy) h
  have hBi : Set.InjOn g ↑B := fun x hx y hy h => hSI (hB hx) (hB hy) h
  have hAin : A.image g ⊆ T := by intro z hz; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz; exact hST x (hA hx)
  have hBin : B.image g ⊆ T := by intro z hz; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz; exact hST x (hB hx)
  have hsumg : ∀ C : Finset ℝ, C⊆S → (((C.image g).sum id:ℤ):ℚ) = (D:ℚ)*f (C.sum id) := by
    intro C hC
    have hCi : Set.InjOn g ↑C := fun x hx y hy h => hSI (hC hx) (hC hy) h
    rw [Finset.sum_image hCi]
    push_cast
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    exact hg x (hxP x (hSP (hC hx)))
  have heq : (A.image g).sum id = (B.image g).sum id := by
    have h1 := hsumg A hA
    have h2 := hsumg B hB
    rw [hs] at h1
    exact_mod_cast h1.trans h2.symm
  have heqcard : (A.image g).card = (B.image g).card := by
    rw [Finset.card_image_of_injOn hAi,Finset.card_image_of_injOn hBi,hcAB]
  have heqIm := affine_integer_tie T hTf (A.image g) (B.image g) hAin hBin heqcard heq
  ext x
  constructor
  · intro hx
    have hh : g x ∈ B.image g := by rw [← heqIm]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hh
    have hexy := hSI (hB hy) (hA hx) he
    rwa [hexy] at hy
  · intro hx
    have hh : g x ∈ A.image g := by rw [heqIm]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hh
    have hexy := hSI (hA hy) (hB hx) he
    rwa [hexy] at hy


private theorem real_tie_smaller (A B : Finset ℝ) (m M : ℝ) (t : ℕ)
    (ht : 5 ≤ t) (hm : 0 < m) (hmM : m ≤ M)
    (hratio : 0 < ((t:ℤ)-1)/2 → ((((t:ℤ)-1)/2:ℤ):ℝ)*M ≤ ((((t:ℤ)-1)/2+1:ℤ):ℝ)*m)
    (hA : ∀ x ∈ A, x ≤ M) (hB : ∀ x ∈ B, m ≤ x)
    (htot : A.card+B.card ≤ t) (hab : A.card < B.card) : A.sum id < B.sum id := by
  classical
  let L : ℤ := ((t:ℤ)-1)/2
  have hL : 0 < L := by dsimp [L]; omega
  have hmax : (A.card:ℤ) ≤ L := by dsimp [L]; omega
  have hmax' : (A.card:ℝ) ≤ (L:ℝ) := by exact_mod_cast hmax
  have hu : A.sum id ≤ (A.card:ℝ)*M := by
    calc
      A.sum id ≤ ∑ _x ∈ A, M := by apply Finset.sum_le_sum; exact hA
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have hl : (B.card:ℝ)*m ≤ B.sum id := by
    calc
      (B.card:ℝ)*m = ∑ _x ∈ B, m := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ B.sum id := by apply Finset.sum_le_sum; exact hB
  by_cases ha : A.card = 0
  · have hb : (0:ℝ) < B.card := by exact_mod_cast (show 0 < B.card by omega)
    rw [ha,Nat.cast_zero,zero_mul] at hu
    exact hu.trans_lt ((mul_pos hb hm).trans_le hl)
  have hmany : 1 < B.card := by omega
  have hex : ∃ x ∈ B, m < x := by
    by_contra! hn
    have hsub : B ⊆ ({m} : Finset ℝ) := by
      intro x hx
      exact Finset.mem_singleton.mpr (le_antisymm (hn x hx) (hB x hx))
    have hsmall := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hsmall
    omega
  have hstrict : (B.card:ℝ)*m < B.sum id := by
    calc
      (B.card:ℝ)*m = ∑ _x ∈ B, m := by rw [Finset.sum_const,nsmul_eq_mul]
      _ < B.sum id := by
        apply Finset.sum_lt_sum
        · exact hB
        · exact hex
  have hg : (A.card:ℝ)+1 ≤ (B.card:ℝ) := by
    exact_mod_cast (show A.card+1 ≤ B.card by omega)
  have hr : (L:ℝ)*M ≤ ((L:ℝ)+1)*m := by
    have hh : (L:ℝ)*M ≤ ((L+1:ℤ):ℝ)*m := hratio hL
    simpa only [Int.cast_add,Int.cast_one] using hh
  have hgap := mul_le_mul_of_nonneg_right hmax' (sub_nonneg.mpr hmM)
  have hb := mul_le_mul_of_nonneg_right hg hm.le
  exact hu.trans_lt (lt_of_le_of_lt (by linarith only [hr,hgap,hb]) hstrict)

theorem sharp8_real_direct (P : Finset ℝ) (m M : ℝ) (t : ℕ)
    (ht : 5 ≤ t) (hm : 0 < m)
    (hratio : 0 < ((t:ℤ)-1)/2 → ((((t:ℤ)-1)/2:ℤ):ℝ)*M ≤ ((((t:ℤ)-1)/2+1:ℤ):ℝ)*m)
    (hp : ∀ x ∈ P, m ≤ x ∧ x ≤ M) (hc : 7*2^(t-5) < P.card) :
    ∃ S : Finset ℝ, S ⊆ P ∧ S.card = t ∧
      ∀ A B : Finset ℝ, A ⊆ S → B ⊆ S → A.sum id = B.sum id → A = B := by
  classical
  obtain ⟨S,hSP,hSc,hSf⟩ := affine_eight_propagation_real P t ht
    (fun x hx => hm.trans_le (hp x hx).1) hc
  refine ⟨S,hSP,hSc,?_⟩
  intro A B hA hB heq
  refine hSf A B hA hB ?_ heq
  obtain ⟨p,hp'⟩ := Finset.card_pos.mp (show 0 < P.card from lt_of_le_of_lt (Nat.zero_le _) hc)
  have hmM := (hp p hp').1.trans (hp p hp').2
  let I := A ∩ B
  have hIA : I ⊆ A := Finset.inter_subset_left
  have hIB : I ⊆ B := Finset.inter_subset_right
  have hsa : (A \ I).sum id + I.sum id = A.sum id := Finset.sum_sdiff hIA
  have hsb : (B \ I).sum id + I.sum id = B.sum id := Finset.sum_sdiff hIB
  have hd : (A \ I).sum id = (B \ I).sum id := by
    exact add_right_cancel (hsa.trans (heq.trans hsb.symm))
  have hca := Finset.card_sdiff_of_subset hIA
  have hcb := Finset.card_sdiff_of_subset hIB
  have hia := Finset.card_le_card hIA
  have hib := Finset.card_le_card hIB
  have hi : (A ∪ B).card + I.card = A.card + B.card := Finset.card_union_add_card_inter A B
  have hu := Finset.card_le_card (Finset.union_subset hA hB)
  have ha : ∀ x ∈ A \ I, m ≤ x ∧ x ≤ M :=
    fun x hx => hp x (hSP (hA (Finset.mem_sdiff.mp hx).1))
  have hb : ∀ x ∈ B \ I, m ≤ x ∧ x ≤ M :=
    fun x hx => hp x (hSP (hB (Finset.mem_sdiff.mp hx).1))
  rcases lt_trichotomy A.card B.card with hl|he|hg
  · have hh := real_tie_smaller (A \ I) (B \ I) m M t ht hm hmM hratio
      (fun x hx => (ha x hx).2) (fun x hx => (hb x hx).1) (by omega) (by omega)
    exact (ne_of_lt hh hd).elim
  · exact he
  · have hh := real_tie_smaller (B \ I) (A \ I) m M t ht hm hmM hratio
      (fun x hx => (hb x hx).2) (fun x hx => (ha x hx).1) (by omega) (by omega)
    exact (ne_of_lt hh hd.symm).elim
