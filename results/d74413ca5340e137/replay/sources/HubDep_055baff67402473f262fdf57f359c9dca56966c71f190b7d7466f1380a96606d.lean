import Mathlib

open scoped BigOperators

namespace Erdos963RealToPosNatTransport

private lemma posnat_to_posreal_ds
    (M k : ℕ)
    (hN : ∀ (N : Finset ℕ), (∀ n ∈ N, 0 < n) → M ≤ N.card →
      ∃ B : Finset ℕ, B ⊆ N ∧ B.card = k ∧
        (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T))
    (P : Finset ℝ) (hP : ∀ x ∈ P, 0 < x) (hcard : M ≤ P.card) :
    ∃ B : Finset ℝ, B ⊆ P ∧ B.card = k ∧
      (∀ S T : Finset ℝ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T) := by
  classical
  let S_eps : Finset ℝ :=
    ({(1 : ℝ)} ∪ P.image (fun x => x / 2)) ∪
      ((P ×ˢ P).filter (fun p => p.1 ≠ p.2)).image (fun p => |p.1 - p.2| / 3)
  have hS_ne : S_eps.Nonempty := ⟨1, by simp [S_eps]⟩
  let ε : ℝ := S_eps.inf' hS_ne id
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro t ht
    dsimp only [id]
    simp only [S_eps, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ((rfl | ⟨x, hx, rfl⟩) | ⟨p, ⟨⟨_, _⟩, hne⟩, rfl⟩)
    · norm_num
    · linarith [hP x hx]
    · have hpos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
      linarith
  have hε_le_half : ∀ x ∈ P, ε ≤ x / 2 := by
    intro x hx
    have hmem : x / 2 ∈ S_eps := by
      simp only [S_eps, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
    exact Finset.inf'_le id hmem
  have hε_le_gap : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ε ≤ |x - y| / 3 := by
    intro x hx y hy hne
    have hmem : |x - y| / 3 ∈ S_eps := by
      simp only [S_eps, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      exact Or.inr ⟨(x, y), ⟨⟨hx, hy⟩, hne⟩, rfl⟩
    exact Finset.inf'_le id hmem
  let V := Submodule.span ℚ (P : Set ℝ)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ P.finite_toSet
  let b := Module.finBasis ℚ V
  have hv_eq : ∀ v : V, (v : ℝ) = ∑ i, ((b.repr v i : ℚ) : ℝ) * ((b i : V) : ℝ) := by
    intro v
    have h1 := congrArg (fun u : V => (u : ℝ)) (b.sum_repr v)
    simpa only [Submodule.coe_sum, SetLike.val_smul, Rat.smul_def] using h1.symm
  let M_coeff : ℝ :=
    1 + ∑ x ∈ P.attach, ∑ i, |((b.repr ⟨x.1, Submodule.subset_span x.2⟩ i : ℚ) : ℝ)|
  have hM_nonneg : ∀ x ∈ P.attach,
      0 ≤ ∑ i, |((b.repr ⟨x.1, Submodule.subset_span x.2⟩ i : ℚ) : ℝ)| := by
    intro x _
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM_pos : 0 < M_coeff := by
    have hs : 0 ≤ ∑ x ∈ P.attach, ∑ i, |((b.repr ⟨x.1, Submodule.subset_span x.2⟩ i : ℚ) : ℝ)| :=
      Finset.sum_nonneg hM_nonneg
    dsimp only [M_coeff]
    linarith
  have hM_le : ∀ (x : ℝ) (hx : x ∈ P),
      ∑ i, |((b.repr ⟨x, Submodule.subset_span hx⟩ i : ℚ) : ℝ)| ≤ M_coeff := by
    intro x hx
    have hle := Finset.single_le_sum hM_nonneg (Finset.mem_attach P ⟨x, hx⟩)
    dsimp only [M_coeff]
    linarith
  let δ : ℝ := ε / (2 * M_coeff)
  have hδ_pos : 0 < δ := div_pos hε_pos (by linarith)
  have hq_exists : ∀ i, ∃ qi : ℚ, |((qi : ℚ) : ℝ) - ((b i : V) : ℝ)| < δ := by
    intro i
    obtain ⟨qi, h1, h2⟩ := exists_rat_btwn (by linarith : ((b i : V) : ℝ) - δ < ((b i : V) : ℝ) + δ)
    exact ⟨qi, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hq_exists
  let φ : V → ℚ := fun v => ∑ i, b.repr v i * q i
  have hφ_add : ∀ u v : V, φ (u + v) = φ u + φ v := by
    intro u v
    simp only [φ, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  have hφ_zero : φ 0 = 0 := by
    simp only [φ, map_zero, Finsupp.zero_apply, zero_mul, Finset.sum_const_zero]
  have hφ_approx : ∀ (x : ℝ) (hx : x ∈ P),
      |((φ ⟨x, Submodule.subset_span hx⟩ : ℚ) : ℝ) - x| < ε := by
    intro x hx
    let v : V := ⟨x, Submodule.subset_span hx⟩
    have hdiff : ((φ v : ℚ) : ℝ) - x =
        ∑ i, ((b.repr v i : ℚ) : ℝ) * (((q i : ℚ) : ℝ) - ((b i : V) : ℝ)) := by
      have h1 : x = ∑ i, ((b.repr v i : ℚ) : ℝ) * ((b i : V) : ℝ) := hv_eq v
      have h2 : ((φ v : ℚ) : ℝ) = ∑ i, ((b.repr v i : ℚ) : ℝ) * ((q i : ℚ) : ℝ) := by
        dsimp only [φ]
        rw [Rat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Rat.cast_mul]
      rw [h2, h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hdiff]
    calc |∑ i, ((b.repr v i : ℚ) : ℝ) * (((q i : ℚ) : ℝ) - ((b i : V) : ℝ))|
        ≤ ∑ i, |((b.repr v i : ℚ) : ℝ) * (((q i : ℚ) : ℝ) - ((b i : V) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |((b.repr v i : ℚ) : ℝ)| * |((q i : ℚ) : ℝ) - ((b i : V) : ℝ)| := by
          refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i, |((b.repr v i : ℚ) : ℝ)| * δ := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (le_of_lt (hq i)) (abs_nonneg _)
      _ = (∑ i, |((b.repr v i : ℚ) : ℝ)|) * δ := by rw [← Finset.sum_mul]
      _ ≤ M_coeff * δ := mul_le_mul_of_nonneg_right (hM_le x hx) (le_of_lt hδ_pos)
      _ = ε / 2 := by
          dsimp only [δ]
          field_simp [ne_of_gt hM_pos]
      _ < ε := by linarith
  have hφ_pos : ∀ (x : ℝ) (hx : x ∈ P), 0 < φ ⟨x, Submodule.subset_span hx⟩ := by
    intro x hx
    have ha := abs_sub_lt_iff.mp (hφ_approx x hx)
    have hhalf := hε_le_half x hx
    have hreal : (0 : ℝ) < ((φ ⟨x, Submodule.subset_span hx⟩ : ℚ) : ℝ) := by
      linarith [hP x hx, ha.2, hhalf]
    exact Rat.cast_pos.mp hreal
  have hφ_inj : ∀ (x : ℝ) (hx : x ∈ P) (y : ℝ) (hy : y ∈ P),
      φ ⟨x, Submodule.subset_span hx⟩ = φ ⟨y, Submodule.subset_span hy⟩ → x = y := by
    intro x hx y hy heq
    by_contra hne
    have hgap := hε_le_gap x hx y hy hne
    have hax := hφ_approx x hx
    have hay := hφ_approx y hy
    have hcast : ((φ ⟨x, Submodule.subset_span hx⟩ : ℚ) : ℝ) =
        ((φ ⟨y, Submodule.subset_span hy⟩ : ℚ) : ℝ) := by rw [heq]
    have htri : |x - y| ≤ |((φ ⟨x, Submodule.subset_span hx⟩ : ℚ) : ℝ) - x| +
        |((φ ⟨y, Submodule.subset_span hy⟩ : ℚ) : ℝ) - y| := by
      have hsub : x - y =
          (x - ((φ ⟨x, Submodule.subset_span hx⟩ : ℚ) : ℝ)) +
            (((φ ⟨y, Submodule.subset_span hy⟩ : ℚ) : ℝ) - y) := by linarith
      calc |x - y|
          = |(x - ((φ ⟨x, Submodule.subset_span hx⟩ : ℚ) : ℝ)) +
              (((φ ⟨y, Submodule.subset_span hy⟩ : ℚ) : ℝ) - y)| := by rw [hsub]
        _ ≤ |x - ((φ ⟨x, Submodule.subset_span hx⟩ : ℚ) : ℝ)| +
              |((φ ⟨y, Submodule.subset_span hy⟩ : ℚ) : ℝ) - y| := abs_add_le _ _
        _ = |((φ ⟨x, Submodule.subset_span hx⟩ : ℚ) : ℝ) - x| +
              |((φ ⟨y, Submodule.subset_span hy⟩ : ℚ) : ℝ) - y| := by
            rw [abs_sub_comm x]
    linarith
  let D : ℕ := ∏ x ∈ P.attach, (φ ⟨x.1, Submodule.subset_span x.2⟩).den
  have hD_pos : 0 < D := Finset.prod_pos fun x _ => Rat.den_pos _
  let n : ℝ → ℕ := fun x =>
    if hx : x ∈ P then
      (φ ⟨x, Submodule.subset_span hx⟩).num.toNat *
        (D / (φ ⟨x, Submodule.subset_span hx⟩).den)
    else 0
  have hn_cast : ∀ (x : ℝ) (hx : x ∈ P),
      ((n x : ℕ) : ℚ) = (D : ℚ) * φ ⟨x, Submodule.subset_span hx⟩ := by
    intro x hx
    let r : ℚ := φ ⟨x, Submodule.subset_span hx⟩
    have hr_pos : 0 < r := hφ_pos x hx
    have hr_num_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
    have htoNat : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg (le_of_lt hr_num_pos)
    have htoNatQ : ((r.num.toNat : ℕ) : ℚ) = (r.num : ℚ) := by
      exact_mod_cast htoNat
    have hdvd : r.den ∣ D := Finset.dvd_prod_of_mem
      (fun y : {y // y ∈ P} => (φ ⟨y.1, Submodule.subset_span y.2⟩).den)
      (Finset.mem_attach P ⟨x, hx⟩)
    have hmul_den : D / r.den * r.den = D := Nat.div_mul_cancel hdvd
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Rat.den_pos r))
    have hr_eq : r * (r.den : ℚ) = (r.num : ℚ) := by
      have hdiv : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
      calc r * (r.den : ℚ)
          = ((r.num : ℚ) / (r.den : ℚ)) * (r.den : ℚ) := by rw [hdiv]
        _ = (r.num : ℚ) := div_mul_cancel₀ _ hden_ne
    have hnx : n x = r.num.toNat * (D / r.den) := by
      simp [n, hx, r]
    apply mul_right_cancel₀ hden_ne
    rw [hnx, Nat.cast_mul, htoNatQ, mul_assoc]
    have hmul_denQ : ((D / r.den : ℕ) : ℚ) * (r.den : ℚ) = (D : ℚ) := by
      exact_mod_cast hmul_den
    rw [hmul_denQ, mul_assoc, hr_eq, mul_comm]
  have hn_pos : ∀ x ∈ P, 0 < n x := by
    intro x hx
    have h1 : (0 : ℚ) < ((n x : ℕ) : ℚ) := by
      rw [hn_cast x hx]
      exact mul_pos (Nat.cast_pos.mpr hD_pos) (hφ_pos x hx)
    exact Nat.cast_pos.mp h1
  have hn_inj : Set.InjOn n (P : Set ℝ) := by
    intro x hx y hy heq
    have h1 : (D : ℚ) * φ ⟨x, Submodule.subset_span hx⟩ =
        (D : ℚ) * φ ⟨y, Submodule.subset_span hy⟩ := by
      rw [← hn_cast x hx, ← hn_cast y hy, heq]
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
    exact hφ_inj x hx y hy (mul_left_cancel₀ hD_ne h1)
  have hn_sum_eq : ∀ (S T : Finset ℝ), S ⊆ P → T ⊆ P →
      (∑ x ∈ S, x) = (∑ x ∈ T, x) → (∑ x ∈ S, n x) = (∑ x ∈ T, n x) := by
    intro S T hS hT hsum
    let lift : ℝ → V := fun x => if hx : x ∈ P then ⟨x, Submodule.subset_span hx⟩ else 0
    have hlift_val : ∀ (U : Finset ℝ), U ⊆ P → ((∑ x ∈ U, lift x : V) : ℝ) = ∑ x ∈ U, x := by
      intro U hU
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [lift, hU hx]
    have hV_eq : (∑ x ∈ S, lift x : V) = ∑ x ∈ T, lift x := by
      apply Subtype.ext
      rw [hlift_val S hS, hlift_val T hT, hsum]
    have hφ_eq : ∀ (U : Finset ℝ),
        φ (∑ x ∈ U, lift x) = ∑ x ∈ U, φ (lift x) := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp [hφ_zero]
      | @insert a u ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hφ_add, ih]
    have hsum_φ : ∑ x ∈ S, φ (lift x) = ∑ x ∈ T, φ (lift x) := by
      rw [← hφ_eq S, ← hφ_eq T, hV_eq]
    have hsum_Q : ((∑ x ∈ S, n x : ℕ) : ℚ) = ((∑ x ∈ T, n x : ℕ) : ℚ) := by
      rw [Nat.cast_sum, Nat.cast_sum]
      have hconv : ∀ (U : Finset ℝ), U ⊆ P →
          ∑ x ∈ U, ((n x : ℕ) : ℚ) = (D : ℚ) * ∑ x ∈ U, φ (lift x) := by
        intro U hU
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hn_cast x (hU hx)]
        simp [lift, hU hx]
      rw [hconv S hS, hconv T hT, hsum_φ]
    exact Nat.cast_injective hsum_Q
  let N : Finset ℕ := P.image n
  have hN_pos : ∀ m ∈ N, 0 < m := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    exact hn_pos x hx
  have hN_card : M ≤ N.card := by
    have : N.card = P.card := Finset.card_image_of_injOn hn_inj
    omega
  obtain ⟨B_N, hBN_sub, hBN_card, hBN_ds⟩ := hN N hN_pos hN_card
  let B : Finset ℝ := P.filter (fun x => n x ∈ B_N)
  have hB_sub : B ⊆ P := Finset.filter_subset _ _
  have hB_img : B.image n = B_N := by
    ext m
    simp only [B, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hmx⟩, rfl⟩
      exact hmx
    · intro hm
      rcases Finset.mem_image.mp (hBN_sub hm) with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, hm⟩, rfl⟩
  have hB_card : B.card = k := by
    have hinjB : Set.InjOn n (B : Set ℝ) := hn_inj.mono (by exact_mod_cast hB_sub)
    rw [← Finset.card_image_of_injOn hinjB, hB_img, hBN_card]
  refine ⟨B, hB_sub, hB_card, ?_⟩
  intro S T hS hT hsum
  have hS_P : S ⊆ P := hS.trans hB_sub
  have hT_P : T ⊆ P := hT.trans hB_sub
  have hn_eq : (∑ x ∈ S, n x) = (∑ x ∈ T, n x) := hn_sum_eq S T hS_P hT_P hsum
  have hinjS : Set.InjOn n (S : Set ℝ) := hn_inj.mono (by exact_mod_cast hS_P)
  have hinjT : Set.InjOn n (T : Set ℝ) := hn_inj.mono (by exact_mod_cast hT_P)
  have himg_sum : (∑ m ∈ S.image n, m) = (∑ m ∈ T.image n, m) := by
    rw [Finset.sum_image (fun a ha b hb h => hinjS ha hb h),
      Finset.sum_image (fun a ha b hb h => hinjT ha hb h), hn_eq]
  have himg_eq : S.image n = T.image n := by
    refine hBN_ds (S.image n) (T.image n) ?_ ?_ himg_sum
    · rw [← hB_img]
      exact Finset.image_subset_image hS
    · rw [← hB_img]
      exact Finset.image_subset_image hT
  ext x
  constructor
  · intro hx
    have hmem : n x ∈ T.image n := by
      rw [← himg_eq]
      exact Finset.mem_image_of_mem n hx
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
    have hxy : y = x := hn_inj (hT_P hy) (hS_P hx) hyx
    rwa [← hxy]
  · intro hx
    have hmem : n x ∈ S.image n := by
      rw [himg_eq]
      exact Finset.mem_image_of_mem n hx
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
    have hxy : y = x := hn_inj (hS_P hy) (hT_P hx) hyx
    rwa [← hxy]

private lemma posreal_to_real_2M_ds
    (M k : ℕ)
    (hP : ∀ (P : Finset ℝ), (∀ x ∈ P, 0 < x) → M ≤ P.card →
      ∃ B : Finset ℝ, B ⊆ P ∧ B.card = k ∧
        (∀ S T : Finset ℝ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T))
    (A : Finset ℝ) (hcard : 2 * M ≤ A.card) :
    ∃ B : Finset ℝ, B ⊆ A ∧ B.card = k ∧
      (∀ S T : Finset ℝ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T) := by
  classical
  let A₀ : Finset ℝ := A.erase 0
  have hA₀_card : A.card ≤ A₀.card + 1 := by
    by_cases h0 : (0 : ℝ) ∈ A
    · have h1 : A₀.card + 1 = A.card := Finset.card_erase_add_one h0
      omega
    · have h1 : A₀ = A := Finset.erase_eq_of_notMem h0
      rw [h1]
      omega
  let P : Finset ℝ := A₀.image abs
  have hP_pos : ∀ y ∈ P, 0 < y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact abs_pos.mpr (Finset.ne_of_mem_erase hx)
  have hP_card : M ≤ P.card := by
    have hfib : A₀.card = ∑ y ∈ P, (A₀.filter (fun x => |x| = y)).card := by
      simpa [P] using (Finset.card_eq_sum_card_image abs A₀)
    have hle2 : ∀ y ∈ P, (A₀.filter (fun x => |x| = y)).card ≤ 2 := by
      intro y _
      have hsub : A₀.filter (fun x => |x| = y) ⊆ ({y, -y} : Finset ℝ) := by
        intro x hx
        have hxy : |x| = y := (Finset.mem_filter.mp hx).2
        have hcases : x = y ∨ x = -y := by
          rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩
          · left; linarith
          · right; linarith
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hcases
      calc (A₀.filter (fun x => |x| = y)).card
          ≤ ({y, -y} : Finset ℝ).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have hsum_le : A₀.card ≤ 2 * P.card := by
      calc A₀.card
          = ∑ y ∈ P, (A₀.filter (fun x => |x| = y)).card := hfib
        _ ≤ ∑ _y ∈ P, 2 := Finset.sum_le_sum hle2
        _ = P.card * 2 := by simp
        _ = 2 * P.card := Nat.mul_comm _ _
    have h2 : 2 * M ≤ 2 * P.card + 1 :=
      le_trans hcard (le_trans hA₀_card (Nat.add_le_add_right hsum_le 1))
    omega
  obtain ⟨B₀, hB₀_sub, hB₀_card, hB₀_ds⟩ := hP P hP_pos hP_card
  have hf_ex : ∀ y : ℝ, ∃ x : ℝ, y ∈ B₀ → x ∈ A₀ ∧ |x| = y := by
    intro y
    by_cases hy : y ∈ B₀
    · rcases Finset.mem_image.mp (hB₀_sub hy) with ⟨x, hx, hxy⟩
      exact ⟨x, fun _ => ⟨hx, hxy⟩⟩
    · exact ⟨0, fun h => False.elim (hy h)⟩
  choose f hf using hf_ex
  have hf_mem : ∀ y ∈ B₀, f y ∈ A := fun y hy => Finset.mem_of_mem_erase (hf y hy).1
  have hf_abs : ∀ y ∈ B₀, |f y| = y := fun y hy => (hf y hy).2
  have hf_sign : ∀ y ∈ B₀, f y = y ∨ f y = -y := by
    intro y hy
    have hab := hf_abs y hy
    rcases abs_cases (f y) with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; linarith
    · right; linarith
  have hf_inj : Set.InjOn f (B₀ : Set ℝ) := by
    intro y₁ hy₁ y₂ hy₂ heq
    rw [← hf_abs y₁ hy₁, ← hf_abs y₂ hy₂, heq]
  let B : Finset ℝ := B₀.image f
  have hB_sub : B ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact hf_mem y hy
  have hB_card : B.card = k := by
    rw [Finset.card_image_of_injOn hf_inj, hB₀_card]
  refine ⟨B, hB_sub, hB_card, ?_⟩
  intro S T hS hT hsum
  let S₀ : Finset ℝ := B₀.filter (fun y => f y ∈ S)
  let T₀ : Finset ℝ := B₀.filter (fun y => f y ∈ T)
  have hS₀_sub : S₀ ⊆ B₀ := Finset.filter_subset _ _
  have hT₀_sub : T₀ ⊆ B₀ := Finset.filter_subset _ _
  have hS₀_img : S₀.image f = S := by
    ext x
    simp only [S₀, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨_, hyS⟩, rfl⟩
      exact hyS
    · intro hx
      rcases Finset.mem_image.mp (hS hx) with ⟨y, hy, rfl⟩
      exact ⟨y, ⟨hy, hx⟩, rfl⟩
  have hT₀_img : T₀.image f = T := by
    ext x
    simp only [T₀, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨_, hyT⟩, rfl⟩
      exact hyT
    · intro hx
      rcases Finset.mem_image.mp (hT hx) with ⟨y, hy, rfl⟩
      exact ⟨y, ⟨hy, hx⟩, rfl⟩
  have hsum_f : (∑ y ∈ S₀, f y) = (∑ y ∈ T₀, f y) := by
    have hinjS : Set.InjOn f (S₀ : Set ℝ) := hf_inj.mono (by exact_mod_cast hS₀_sub)
    have hinjT : Set.InjOn f (T₀ : Set ℝ) := hf_inj.mono (by exact_mod_cast hT₀_sub)
    have h1 : ∑ x ∈ S, x = ∑ y ∈ S₀, f y := by
      rw [← hS₀_img]
      exact Finset.sum_image (f := id) (fun a ha b hb h => hinjS ha hb h)
    have h2 : ∑ x ∈ T, x = ∑ y ∈ T₀, f y := by
      rw [← hT₀_img]
      exact Finset.sum_image (f := id) (fun a ha b hb h => hinjT ha hb h)
    linarith
  let P_pos : Finset ℝ := B₀.filter (fun y => f y = y)
  let P_neg : Finset ℝ := B₀.filter (fun y => f y ≠ y)
  have hshift : ∀ (U : Finset ℝ), U ⊆ B₀ →
      ∑ y ∈ (U ∩ P_pos) ∪ (P_neg \ U), y = (∑ y ∈ P_neg, y) + ∑ y ∈ U, f y := by
    intro U hU
    have hdisj1 : Disjoint (U ∩ P_pos) (P_neg \ U) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_inter.mp hy1).1
    have hdisj2 : Disjoint (P_neg \ U) (U ∩ P_neg) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_sdiff.mp hy1).2 (Finset.mem_inter.mp hy2).1
    have hPneg_eq : (P_neg \ U) ∪ (U ∩ P_neg) = P_neg := by
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hdisj3 : Disjoint (U ∩ P_pos) (U ∩ P_neg) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have h1 : f y = y := (Finset.mem_filter.mp (Finset.mem_inter.mp hy1).2).2
      have h2 : f y ≠ y := (Finset.mem_filter.mp (Finset.mem_inter.mp hy2).2).2
      exact h2 h1
    have hU_eq : (U ∩ P_pos) ∪ (U ∩ P_neg) = U := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, P_pos, P_neg, Finset.mem_filter]
      constructor
      · rintro (⟨hyU, _⟩ | ⟨hyU, _⟩) <;> exact hyU
      · intro hyU
        by_cases hfy : f y = y
        · exact Or.inl ⟨hyU, hU hyU, hfy⟩
        · exact Or.inr ⟨hyU, hU hyU, hfy⟩
    have hsum1 : ∑ y ∈ (U ∩ P_pos) ∪ (P_neg \ U), y =
        (∑ y ∈ U ∩ P_pos, y) + ∑ y ∈ P_neg \ U, y := Finset.sum_union hdisj1
    have hsum2 : ∑ y ∈ P_neg, y = (∑ y ∈ P_neg \ U, y) + ∑ y ∈ U ∩ P_neg, y := by
      conv_lhs => rw [← hPneg_eq]
      exact Finset.sum_union hdisj2
    have hsum3 : ∑ y ∈ U, f y = (∑ y ∈ U ∩ P_pos, f y) + ∑ y ∈ U ∩ P_neg, f y := by
      conv_lhs => rw [← hU_eq]
      exact Finset.sum_union hdisj3
    have hsum3_pos : ∑ y ∈ U ∩ P_pos, f y = ∑ y ∈ U ∩ P_pos, y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
    have hsum3_neg : ∑ y ∈ U ∩ P_neg, f y = -(∑ y ∈ U ∩ P_neg, y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyB : y ∈ B₀ := hU (Finset.mem_inter.mp hy).1
      have hne : f y ≠ y := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
      rcases hf_sign y hyB with h1 | h2
      · exact False.elim (hne h1)
      · exact h2
    linarith
  let S' : Finset ℝ := (S₀ ∩ P_pos) ∪ (P_neg \ S₀)
  let T' : Finset ℝ := (T₀ ∩ P_pos) ∪ (P_neg \ T₀)
  have hS'_sub : S' ⊆ B₀ := by
    intro y hy
    simp only [S', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, P_pos, P_neg,
      Finset.mem_filter] at hy
    rcases hy with ⟨hyS, _, _⟩ | ⟨⟨hyB, _⟩, _⟩
    · exact hS₀_sub hyS
    · exact hyB
  have hT'_sub : T' ⊆ B₀ := by
    intro y hy
    simp only [T', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, P_pos, P_neg,
      Finset.mem_filter] at hy
    rcases hy with ⟨hyT, _, _⟩ | ⟨⟨hyB, _⟩, _⟩
    · exact hT₀_sub hyT
    · exact hyB
  have hS'_eq_T' : S' = T' := by
    refine hB₀_ds S' T' hS'_sub hT'_sub ?_
    rw [hshift S₀ hS₀_sub, hshift T₀ hT₀_sub, hsum_f]
  have hS₀_eq_T₀ : S₀ = T₀ := by
    ext y
    constructor
    · intro hyS
      have hyB : y ∈ B₀ := hS₀_sub hyS
      by_cases hfy : f y = y
      · have hyS' : y ∈ S' := Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hyS, Finset.mem_filter.mpr ⟨hyB, hfy⟩⟩)
        rw [hS'_eq_T'] at hyS'
        simp only [T', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, P_pos, P_neg,
          Finset.mem_filter] at hyS'
        rcases hyS' with ⟨hyT, _, _⟩ | ⟨⟨_, hne⟩, _⟩
        · exact hyT
        · exact False.elim (hne hfy)
      · by_contra hyT
        have hyT' : y ∈ T' := Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyB, hfy⟩, hyT⟩)
        rw [← hS'_eq_T'] at hyT'
        simp only [S', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, P_pos, P_neg,
          Finset.mem_filter] at hyT'
        rcases hyT' with ⟨_, _, heq⟩ | ⟨_, hnotS⟩
        · exact hfy heq
        · exact hnotS hyS
    · intro hyT
      have hyB : y ∈ B₀ := hT₀_sub hyT
      by_cases hfy : f y = y
      · have hyT' : y ∈ T' := Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hyT, Finset.mem_filter.mpr ⟨hyB, hfy⟩⟩)
        rw [← hS'_eq_T'] at hyT'
        simp only [S', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, P_pos, P_neg,
          Finset.mem_filter] at hyT'
        rcases hyT' with ⟨hyS, _, _⟩ | ⟨⟨_, hne⟩, _⟩
        · exact hyS
        · exact False.elim (hne hfy)
      · by_contra hyS
        have hyS' : y ∈ S' := Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyB, hfy⟩, hyS⟩)
        rw [hS'_eq_T'] at hyS'
        simp only [T', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, P_pos, P_neg,
          Finset.mem_filter] at hyS'
        rcases hyS' with ⟨_, _, heq⟩ | ⟨_, hnotT⟩
        · exact hfy heq
        · exact hnotT hyT
  rw [← hS₀_img, ← hT₀_img, hS₀_eq_T₀]

end Erdos963RealToPosNatTransport

theorem erdos963_real_to_posnat_and_signed_128_transport_engine :
    (∀ (M k : ℕ),
      (∀ (N : Finset ℕ), (∀ n ∈ N, 0 < n) → M ≤ N.card →
        ∃ B : Finset ℕ, B ⊆ N ∧ B.card = k ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) →
      (∀ (P : Finset ℝ), (∀ x ∈ P, 0 < x) → M ≤ P.card →
        ∃ B : Finset ℝ, B ⊆ P ∧ B.card = k ∧
          (∀ S T : Finset ℝ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T))) ∧
    (∀ (M k : ℕ),
      (∀ (P : Finset ℝ), (∀ x ∈ P, 0 < x) → M ≤ P.card →
        ∃ B : Finset ℝ, B ⊆ P ∧ B.card = k ∧
          (∀ S T : Finset ℝ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) →
      (∀ (A : Finset ℝ), 2 * M ≤ A.card →
        ∃ B : Finset ℝ, B ⊆ A ∧ B.card = k ∧
          (∀ S T : Finset ℝ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T))) ∧
    ((∀ (N : Finset ℕ), (∀ n ∈ N, 0 < n) → 64 ≤ N.card →
        ∃ B : Finset ℕ, B ⊆ N ∧ B.card = 7 ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) →
      (∀ (A : Finset ℝ), 128 ≤ A.card →
        ∃ B : Finset ℝ, B ⊆ A ∧ B.card = 7 ∧
          (∀ S T : Finset ℝ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T))) := by
  refine ⟨fun M k hN P hP hcard =>
      Erdos963RealToPosNatTransport.posnat_to_posreal_ds M k hN P hP hcard,
    fun M k hP A hcard =>
      Erdos963RealToPosNatTransport.posreal_to_real_2M_ds M k hP A hcard,
    fun hN64 A hcard => ?_⟩
  exact Erdos963RealToPosNatTransport.posreal_to_real_2M_ds 64 7
    (Erdos963RealToPosNatTransport.posnat_to_posreal_ds 64 7 hN64) A (by omega)
