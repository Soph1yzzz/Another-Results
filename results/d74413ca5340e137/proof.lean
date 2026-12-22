import Mathlib
import HubDep_d8ac1620ccfa2eb7265d577fe02a51153cffe7f261bf4dc4792062b34e359067
import HubDep_a7cc48b27717b97562c1531befd8dc905c89a62325976978da313596b01b322b
import HubDep_59650f2086c79d3256ec1da446842852bb4eb06dbd1dc557b22c2f34bd4653d5
import HubDep_055baff67402473f262fdf57f359c9dca56966c71f190b7d7466f1380a96606d
import HubDep_cc15d7bab74dd16c2e463dae0277014f7107f669192bad6621f858a40fa740dd
import HubDep_34e10e0b3a8cf2461575d165f92195ac695b0394c870217b4cc099841a51eb5b
import HubDep_3344c495c71caf5fc1fe8b8bdef90c6af094d8e29153f77c2c863ad99b40f016

open scoped BigOperators

namespace E963TerminalCandidate

abbrev SumInjective {α : Type*} [AddCommMonoid α] (B : Finset α) : Prop :=
  ∀ S T : Finset α, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T

abbrev OddNat (m k : ℕ) : Prop :=
  ∀ O : Finset ℕ, (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → m ≤ O.card →
    ∃ B : Finset ℕ, B ⊆ O ∧ B.card = k ∧ SumInjective B

abbrev PosNat (m k : ℕ) : Prop :=
  ∀ A : Finset ℕ, (∀ x ∈ A, 0 < x) → m ≤ A.card →
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = k ∧ SumInjective B

abbrev AnyReal (m k : ℕ) : Prop :=
  ∀ A : Finset ℝ, m ≤ A.card →
    ∃ B : Finset ℝ, B ⊆ A ∧ B.card = k ∧ SumInjective B

private abbrev total (S : Finset ℤ) : ℤ := S.sum id

private abbrev Ordinary (F : Finset ℤ) : Prop :=
  ∀ S T : Finset ℤ, S ⊆ F → T ⊆ F → total S = total T → S = T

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

-- Shared exact-size integer to at-least-size natural transport.
private theorem natOddOfIntExact {m k : ℕ}
    (h : ∀ I : Finset ℤ, I.card = m → (∀ z ∈ I, 0 < z ∧ z % 2 = 1) →
      ∃ C ⊆ I, C.card = k ∧ Ordinary C) :
    OddNat m k := by
  classical
  intro O hO hCard
  obtain ⟨U, hUO, hUCard⟩ := Finset.exists_subset_card_eq hCard
  let ofN : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), by
    intro m n h
    change (m : ℤ) = (n : ℤ) at h
    exact Int.ofNat_inj.mp h⟩
  let I : Finset ℤ := U.map ofN
  have hICard : I.card = m := by
    simpa only [I, Finset.card_map] using hUCard
  have hIPos : ∀ z ∈ I, 0 < z := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hz
    change (0 : ℤ) < (n : ℤ)
    exact_mod_cast (hO n (hUO hn)).1
  have hIOdd : ∀ z ∈ I, z % 2 = 1 := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hz
    change (n : ℤ) % 2 = 1
    have hmod := (hO n (hUO hn)).2
    first | exact_mod_cast hmod | omega
  obtain ⟨C, hCI, hCCard, hOrd⟩ :=
    h I hICard (fun z hz => ⟨hIPos z hz, hIOdd z hz⟩)
  let V : Finset ℕ := U.filter (fun n => ofN n ∈ C)
  have hVmap : V.map ofN = C := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hz
      exact (Finset.mem_filter.mp hn).2
    · intro hz
      obtain ⟨n, hn, hnz⟩ := Finset.mem_map.mp (hCI hz)
      have hc : ofN n ∈ C := by simpa only [hnz] using hz
      exact Finset.mem_map.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, hc⟩, hnz⟩
  have hVO : V ⊆ O := by
    intro n hn
    exact hUO (Finset.mem_filter.mp hn).1
  refine ⟨V, hVO, ?_, ?_⟩
  · rw [← hCCard, ← hVmap, Finset.card_map]
  · intro S T hS hT hEq
    have map_into (F : Finset ℕ) (hF : F ⊆ V) : F.map ofN ⊆ C := by
      rw [← hVmap]
      intro z hz
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_map.mpr ⟨n, hF hn, rfl⟩
    have map_sum (F : Finset ℕ) : (F.map ofN).sum id = ((F.sum id : ℕ) : ℤ) := by
      rw [Finset.sum_map]
      change (∑ n ∈ F, (n : ℤ)) = ((∑ n ∈ F, n : ℕ) : ℤ)
      rw [Nat.cast_sum]
    have hmEq : (S.map ofN).sum id = (T.map ofN).sum id := by
      rw [map_sum S, map_sum T]
      exact congrArg (fun n : ℕ => (n : ℤ)) hEq
    have hMaps := hOrd (S.map ofN) (T.map ofN) (map_into S hS) (map_into T hT) hmEq
    ext n
    have mem_mapped (F : Finset ℕ) : ofN n ∈ F.map ofN ↔ n ∈ F := by
      constructor
      · intro hn
        obtain ⟨m, hm, hmn⟩ := Finset.mem_map.mp hn
        have hmn' := ofN.injective hmn
        simpa only [hmn'] using hm
      · intro hn
        exact Finset.mem_map.mpr ⟨n, hn, rfl⟩
    rw [← mem_mapped S, hMaps, mem_mapped T]

-- The tuple-to-ordinary helper below is the exact checked source from Odd35 @7.
-- Here we sort positive odd inputs themselves; no affine shift or equal-size restriction.
private theorem odd8IntExact (I : Finset ℤ) (h8 : I.card = 8)
    (hPosOdd : ∀ z ∈ I, 0 < z ∧ z % 2 = 1) :
    ∃ C ⊆ I, C.card = 5 ∧ Ordinary C := by
  let xs : List ℤ := I.sort
  have hIn (z : ℤ) (hz : z ∈ xs) : z ∈ I :=
    (Finset.mem_sort (· ≤ ·)).mp hz
  have hs : xs.Pairwise (fun x y : ℤ => x < y) :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort I)
  have hp : ∀ z ∈ xs, 0 < z :=
    fun z hz => (hPosOdd z (hIn z hz)).1
  have ho : ∀ z ∈ xs, z % 2 = 1 :=
    fun z hz => (hPosOdd z (hIn z hz)).2
  have hLen : xs.length = 8 := calc
    _ = I.card := Finset.length_sort (· ≤ ·)
    _ = 8 := h8
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, hw⟩ :=
    _root_.positive_odd8_dissociated5 xs hs hp ho (by omega)
  have hDiss5 : _root_.Diss5 a b c d e := by
    simpa only [_root_.Diss5, _root_.Ternary] using hw
  obtain ⟨hCard, hOrd⟩ := fiveOrdinaryOfSignedDiss5 hDiss5
  refine ⟨fiveSet a b c d e, ?_, hCard, hOrd⟩
  intro z hz
  have hcases : z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e := by
    simpa [fiveSet] using hz
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact hIn _ ha
  · exact hIn _ hb
  · exact hIn _ hc
  · exact hIn _ hd
  · exact hIn _ he

private theorem odd8_nat : OddNat 8 5 :=
  natOddOfIntExact odd8IntExact

private theorem odd8IntForConditional17 (I : Finset ℤ) (h8 : I.card = 8)
    (hPosOdd : ∀ z ∈ I, 0 < z ∧ z % 2 = 1) :
    ∃ C ⊆ I, C.card = 5 ∧
      ∀ S ⊆ C, ∀ T ⊆ C, S.sum id = T.sum id → S = T := by
  obtain ⟨C, hC, hC5, hOrd⟩ := odd8IntExact I h8 hPosOdd
  exact ⟨C, hC, hC5, fun S hS T hT hEq => hOrd S T hS hT hEq⟩

private theorem odd17_nat : OddNat 17 6 := by
  apply natOddOfIntExact
  intro I hI hPosOdd
  have h17 : 17 ≤ I.card := by simpa only [hI] using (Nat.le_refl 17)
  obtain ⟨C, hC, hC6, hOrd⟩ :=
    _root_.Odd17FromAFF14Odd8.main_ge17
      _root_.a1_integer_affine_fourteen odd8IntForConditional17 I h17 hPosOdd
  exact ⟨C, hC, hC6, fun S T hS hT hEq => hOrd S hS T hT hEq⟩

private theorem odd35_nat : OddNat 35 7 := by
  apply natOddOfIntExact
  intro I hI hPosOdd
  exact _root_.positive_odd35_dissociated7_revised I hI
    (fun z hz => (hPosOdd z hz).1) (fun z hz => (hPosOdd z hz).2)

theorem pos64_from_ordinary_odd17_odd35
    (odd17 : OddNat 17 6)
    (odd35 : OddNat 35 7) :
    PosNat 64 7 := by
  have odd5 : OddNat 5 4 := erdos963_unconditional_odd5_ds4_and_int5_aff4_engine.1
  let r := erdos963_positive_parity_ladder_and_pos7_ds4_engine
  have p7 : PosNat 7 4 := r.2.1 odd5
  have p14 : PosNat 14 5 := r.2.2.1 4 8 7 (by decide) (by decide) odd8_nat p7
  have p30 : PosNat 30 6 := r.2.2.1 5 17 14 (by decide) (by decide) odd17 p14
  exact r.2.2.1 6 35 30 (by decide) (by decide) odd35 p30

theorem real128_from_ordinary_odd17_odd35
    (odd17 : OddNat 17 6)
    (odd35 : OddNat 35 7) :
    AnyReal 128 7 :=
  erdos963_real_to_posnat_and_signed_128_transport_engine.2.2
    (pos64_from_ordinary_odd17_odd35 odd17 odd35)

theorem closed_real128 : AnyReal 128 7 :=
  real128_from_ordinary_odd17_odd35 odd17_nat odd35_nat

end E963TerminalCandidate

theorem erdos963_real128_ordinary_ds7 :
    ∀ A : Finset ℝ, 128 ≤ A.card →
      ∃ B : Finset ℝ, B ⊆ A ∧ B.card = 7 ∧
        (∀ S T : Finset ℝ, S ⊆ B → T ⊆ B → S.sum id = T.sum id → S = T) :=
  E963TerminalCandidate.closed_real128
