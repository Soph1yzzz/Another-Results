import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Std

import Lean.Elab.Tactic.Omega

theorem list_upper_bound (f : ℝ → ℝ) (xs : List ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x∈xs, f x≤C := by
  induction xs with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons a xs ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨max C (f a), le_trans hC (le_max_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact le_max_right _ _
    · exact le_trans (h x hx) (le_max_left _ _)

theorem list_positive_margin (xs : List ℝ) (hp : ∀ x∈xs, 0<x) :
    ∃ m : ℝ, 0<m ∧ ∀ x∈xs, m≤x := by
  induction xs with
  | nil => exact ⟨1, by norm_num, by simp⟩
  | cons a xs ih =>
    have ha := hp a (by simp)
    obtain ⟨m,hm,h⟩ := ih (fun x hx => hp x (by simp [hx]))
    refine ⟨min m a, lt_min hm ha, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (h x hx)

theorem positive_rational_linear_map (xs : List ℝ) (hp : ∀ x∈xs, 0<x) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ x∈xs, 0<f x := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let Cx : ℝ → ℝ := fun x => (b.repr x).support.sum (fun i => |((b.repr x i : ℚ) : ℝ)|)
  obtain ⟨C,hC,hCx⟩ := list_upper_bound Cx xs
  obtain ⟨m,hm,hmin⟩ := list_positive_margin xs hp
  let δ := m/(C+1)
  have hδ : 0<δ := div_pos hm (by linarith)
  have hδeq : δ*(C+1)=m := by
    dsimp [δ]
    exact div_mul_cancel₀ m (by linarith)
  have hδC : C*δ < m := by nlinarith
  have hrat : ∀ i : Module.Basis.ofVectorSpaceIndex ℚ ℝ,
      ∃ q : ℚ, b i-δ < (q:ℝ) ∧ (q:ℝ)< b i+δ := by
    intro i
    exact exists_rat_btwn (by linarith)
  let q : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℚ := fun i => Classical.choose (hrat i)
  have hq : ∀ i, |(q i : ℝ)-b i| ≤ δ := by
    intro i
    have hi := Classical.choose_spec (hrat i)
    change b i-δ < (q i:ℝ) ∧ (q i:ℝ)<b i+δ at hi
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  let f : ℝ →ₗ[ℚ] ℚ := b.constr ℚ q
  refine ⟨f, ?_⟩
  intro x hx
  have hmap : (f x : ℝ) = (b.repr x).support.sum
      (fun i => ((b.repr x i : ℚ) : ℝ) * (q i : ℝ)) := by
    dsimp [f]
    rw [Module.Basis.constr_apply]
    simp [Finsupp.sum, Rat.smul_def]
  have hxsum : x = (b.repr x).support.sum
      (fun i => ((b.repr x i : ℚ) : ℝ) * b i) := by
    have hr := b.linearCombination_repr x
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def] using hr.symm
  have hdif : (f x : ℝ)-x = (b.repr x).support.sum
      (fun i => ((b.repr x i : ℚ) : ℝ)*((q i : ℝ)-b i)) := by
    calc
      (f x : ℝ)-x = (b.repr x).support.sum (fun i => ((b.repr x i : ℚ) : ℝ) * (q i : ℝ)) -
          (b.repr x).support.sum (fun i => ((b.repr x i : ℚ) : ℝ) * b i) :=
        congrArg₂ (fun a c : ℝ => a-c) hmap hxsum
      _ = _ := by simp [Finset.sum_sub_distrib, mul_sub]
  have habs : |(f x : ℝ)-x| ≤ C*δ := by
    rw [hdif]
    calc
      |(b.repr x).support.sum (fun i => ((b.repr x i : ℚ) : ℝ)*((q i : ℝ)-b i))| ≤
          (b.repr x).support.sum (fun i => |((b.repr x i : ℚ) : ℝ)*((q i : ℝ)-b i)|) :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ (b.repr x).support.sum (fun i => |((b.repr x i : ℚ) : ℝ)| * δ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hq i) (abs_nonneg _)
      _ = Cx x * δ := by simp [Cx, Finset.sum_mul]
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (hCx x hx) hδ.le
  have hh := (abs_lt.mp (lt_of_le_of_lt habs hδC)).1
  have hxm := hmin x hx
  have hfpos : 0 < (f x : ℝ) := by linarith
  exact_mod_cast hfpos


theorem clear_finite_denominators (xs : List ℚ) :
    ∃ D : Nat, 0<D ∧ ∀ q ∈ xs, ∃ z : Int, (z:ℚ) = (D:ℚ)*q := by
  induction xs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons a xs ih =>
    obtain ⟨D,hD,h⟩ := ih
    refine ⟨D*a.den, Nat.mul_pos hD a.pos, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with hq | hq
    · subst q
      refine ⟨(D:Int)*a.num, ?_⟩
      push_cast
      rw [mul_assoc, Rat.den_mul_eq_num]
    · obtain ⟨z,hz⟩ := h q hq
      refine ⟨(a.den:Int)*z,?_⟩
      push_cast
      rw [hz]
      ring


theorem finite_positive_real_integer_model (A : Finset ℝ) (hp : ∀ x∈A, 0<x) :
    ∃ g : ℝ → ℤ,
      (∀ x∈A, 0<g x) ∧
      (∀ x∈A, ∀ y∈A, x<y → g x<g y) ∧
      (∀ B : Finset ℝ, B⊆A → ∀ f : ℝ → ℤ,
        (∑ x∈B, (f x:ℝ)*x) = 0 → ∑ x∈B, f x*g x = 0) := by
  classical
  let xs := A.toList
  have hmem : ∀ x : ℝ, x∈xs ↔ x∈A := by intro x; simp [xs]
  let diffs := (xs.flatMap (fun x => xs.map (fun y => y-x))).filter (fun z => decide (0<z))
  have hpos : ∀ z∈xs++diffs, 0<z := by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact hp z ((hmem z).mp hz)
    · exact of_decide_eq_true (List.mem_filter.mp hz).2
  obtain ⟨q,hq⟩ := positive_rational_linear_map (xs++diffs) hpos
  have hqpos : ∀ x∈A, 0<q x := by
    intro x hx
    exact hq x (List.mem_append_left _ ((hmem x).mpr hx))
  have hqmono : ∀ x∈A, ∀ y∈A, x<y → q x<q y := by
    intro x hx y hy hxy
    have hm : y-x∈xs.flatMap (fun x => xs.map (fun y => y-x)) :=
      List.mem_flatMap.mpr ⟨x,(hmem x).mpr hx,List.mem_map.mpr ⟨y,(hmem y).mpr hy,rfl⟩⟩
    have hm2 : y-x∈diffs := List.mem_filter.mpr ⟨hm,decide_eq_true (sub_pos.mpr hxy)⟩
    have hlt := hq (y-x) (List.mem_append_right _ hm2)
    have he : 0<q y-q x := by simpa only [map_sub] using hlt
    exact sub_pos.mp he
  obtain ⟨D,hD,hden⟩ := clear_finite_denominators (xs.map q)
  have hDq : 0<(D:ℚ) := by exact_mod_cast hD
  have hex : ∀ x∈A, ∃ z:Int, (z:ℚ)=(D:ℚ)*q x := by
    intro x hx
    exact hden (q x) (List.mem_map.mpr ⟨x,(hmem x).mpr hx,rfl⟩)
  let g : ℝ → Int := fun x => if hx:x∈A then Classical.choose (hex x hx) else 0
  have hg : ∀ x∈A, (g x:ℚ)=(D:ℚ)*q x := by
    intro x hx
    simp only [g,dif_pos hx]
    exact Classical.choose_spec (hex x hx)
  refine ⟨g,?_,?_,?_⟩
  · intro x hx
    have hh : 0<(g x:ℚ) := by rw [hg x hx]; exact mul_pos hDq (hqpos x hx)
    exact_mod_cast hh
  · intro x hx y hy hxy
    have hh : (g x:ℚ)<(g y:ℚ) := by
      rw [hg x hx,hg y hy]
      exact mul_lt_mul_of_pos_left (hqmono x hx y hy hxy) hDq
    exact_mod_cast hh
  · intro B hB f hs
    have hsmul : (∑ x∈B, (f x:ℚ) • x) = 0 := by
      simpa only [Rat.smul_def,Rat.cast_intCast] using hs
    have hqsum : (∑ x∈B, (f x:ℚ)*q x)=0 := by
      have hh := congrArg q hsmul
      simp only [map_sum,map_smul,map_zero] at hh
      simpa only [Rat.smul_def,Rat.cast_id] using hh
    have hzcast : ((∑ x∈B, f x*g x : Int):ℚ)=0 := by
      push_cast
      calc
        (∑ x∈B, (f x:ℚ)*(g x:ℚ)) = ∑ x∈B, (D:ℚ)*((f x:ℚ)*q x) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hg x (hB hx)]
          ring
        _ = (D:ℚ)*(∑ x∈B, (f x:ℚ)*q x) := by rw [Finset.mul_sum]
        _ = 0 := by rw [hqsum,mul_zero]
    exact_mod_cast hzcast

theorem finset_support_card_image_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (z : α → β) (hz : Function.Injective z) (f : β → Int) :
    ((S.image z).filter (fun x => f x ≠ 0)).card =
      (S.filter (fun i => f (z i) ≠ 0)).card := by
  have he : (S.image z).filter (fun x => f x ≠ 0) =
      (S.filter (fun i => f (z i) ≠ 0)).image z := by
    ext x
    constructor
    · intro hx
      obtain ⟨hm,hf⟩ := Finset.mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hf⟩,rfl⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hm,hf⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,hm,rfl⟩,hf⟩
  rw [he,Finset.card_image_of_injective _ hz]

theorem real_evenfree19_of_integer_evenfree19
    (hInt : ∀ P : Finset ℤ, (∀ x∈P, 0<x) → 19≤P.card →
      ∃ C : Finset ℤ, C⊆P ∧ C.card=6 ∧
        ∀ f : ℤ → ℤ, (∀ x∈C, f x=-1 ∨ f x=0 ∨ f x=1) →
          (C.filter (fun x => f x ≠ 0)).card % 2 = 0 →
          (∑ x∈C, f x*x)=0 → ∀ x∈C, f x=0)
    (A : Finset ℝ) (hp : ∀ x∈A, 0<x) (hn : 19≤A.card) :
    ∃ B : Finset ℝ, B⊆A ∧ B.card=6 ∧
      ∀ f : ℝ → ℤ, (∀ x∈B, f x=-1 ∨ f x=0 ∨ f x=1) →
        (B.filter (fun x => f x ≠ 0)).card % 2 = 0 →
        (∑ x∈B, (f x:ℝ)*x)=0 → ∀ x∈B, f x=0 := by
  classical
  obtain ⟨g,hgp,hgm,hgz⟩ := finite_positive_real_integer_model A hp
  have hgi : Set.InjOn g (A : Set ℝ) := by
    intro a ha b hb he
    have ha' : a∈A := ha
    have hb' : b∈A := hb
    rcases lt_trichotomy a b with h|h|h
    · have hh := hgm a ha' b hb' h
      omega
    · exact h
    · have hh := hgm b hb' a ha' h
      omega
  let P := A.image g
  have hPpos : ∀ z∈P, 0<z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact hgp x hx
  have hPcard : P.card=A.card := Finset.card_image_of_injOn hgi
  obtain ⟨C,hC,hCc,hCf⟩ := hInt P hPpos (by omega)
  let B := A.filter (fun x => g x∈C)
  have hB : B⊆A := Finset.filter_subset _ _
  have hBi : Set.InjOn g (B : Set ℝ) := by
    intro a ha b hb he
    exact hgi (hB ha) (hB hb) he
  have hBC : B.image g = C := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hx).2
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hC hz)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hz⟩,rfl⟩
  have hBc : B.card=6 := by
    have he : (B.image g).card=B.card := Finset.card_image_of_injOn hBi
    rw [hBC,hCc] at he
    exact he.symm
  refine ⟨B,hB,hBc,?_⟩
  intro f hf heven hs
  let F : ℤ → ℤ := fun z => if hz : ∃ x∈B, g x=z then f (Classical.choose hz) else 0
  have hF : ∀ x∈B, F (g x)=f x := by
    intro x hx
    have h : ∃ y∈B, g y=g x := ⟨x,hx,rfl⟩
    have he := Classical.choose_spec h
    have heq : Classical.choose h=x := hBi he.1 hx he.2
    simp only [F,dif_pos h,heq]
  have hFC : ∀ z∈C, F z=-1 ∨ F z=0 ∨ F z=1 := by
    intro z hz
    rw [←hBC] at hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rw [hF x hx]
    exact hf x hx
  have him : (B.filter (fun x => f x ≠ 0)).image g = C.filter (fun z => F z ≠ 0) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hx,hfx⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨?_,?_⟩
      · rw [←hBC]
        exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
      · rwa [hF x hx]
    · intro hz
      obtain ⟨hz,hfz⟩ := Finset.mem_filter.mp hz
      rw [←hBC] at hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,by rwa [hF x hx] at hfz⟩,rfl⟩
  have hFcard : (C.filter (fun z => F z ≠ 0)).card % 2 = 0 := by
    rw [←him]
    have hi : Set.InjOn g (↑(B.filter (fun x => f x ≠ 0)) : Set ℝ) := by
      intro a ha b hb he
      exact hBi (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 he
    rw [Finset.card_image_of_injOn hi]
    exact heven
  have hsum := hgz B hB f hs
  have hFsum : ∑ z∈C, F z*z=0 := by
    rw [←hBC,Finset.sum_image (fun x hx y hy he => hBi hx hy he)]
    calc
      _ = ∑ x∈B, f x*g x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hF x hx]
      _ = 0 := hsum
  have hh := hCf F hFC hFcard hFsum
  intro x hx
  have hxC : g x∈C := by rw [←hBC]; exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have he := hh (g x) hxC
  rwa [hF x hx] at he
