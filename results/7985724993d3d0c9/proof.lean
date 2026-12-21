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

theorem positive_integer_linear_model (xs : List ℝ) (hp : ∀ x∈xs, 0<x) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∃ D : Nat, 0 < D ∧ ∃ g : ℝ → Int,
      (∀ x∈xs, 0 < g x) ∧
      (∀ x∈xs, ∀ y∈xs, x < y → g x < g y) ∧
      (∀ x∈xs, (g x : ℚ) = (D : ℚ) * f x) := by
  classical
  let diffs := (xs.flatMap (fun x => xs.map (fun y => y-x))).filter (fun z => decide (0<z))
  have hpos : ∀ z∈xs++diffs, 0<z := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hp z hz
    · exact of_decide_eq_true (List.mem_filter.mp hz).2
  obtain ⟨f,hf⟩ := positive_rational_linear_map (xs++diffs) hpos
  have hfpos : ∀ x∈xs, 0<f x := by
    intro x hx
    exact hf x (List.mem_append_left _ hx)
  have hfmono : ∀ x∈xs, ∀ y∈xs, x<y → f x<f y := by
    intro x hx y hy hxy
    have hmem : y-x∈xs.flatMap (fun x => xs.map (fun y => y-x)) :=
      List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
    have hmem2 : y-x∈diffs :=
      List.mem_filter.mpr ⟨hmem,decide_eq_true (sub_pos.mpr hxy)⟩
    have hlt := hf (y-x) (List.mem_append_right _ hmem2)
    have he : 0 < f y - f x := by simpa only [map_sub] using hlt
    exact sub_pos.mp he
  obtain ⟨D,hD,hden⟩ := clear_finite_denominators (xs.map f)
  have hDq : 0<(D:ℚ) := by exact_mod_cast hD
  have hex : ∀ x∈xs, ∃ z:Int, (z:ℚ) = (D:ℚ)*f x := by
    intro x hx
    exact hden (f x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  let g : ℝ → Int := fun x => if hx:x∈xs then Classical.choose (hex x hx) else 0
  have hg : ∀ x∈xs, (g x:ℚ) = (D:ℚ)*f x := by
    intro x hx
    simp only [g,dif_pos hx]
    exact Classical.choose_spec (hex x hx)
  have hgp : ∀ x∈xs, 0<g x := by
    intro x hx
    have hh : 0<(g x:ℚ) := by rw [hg x hx]; exact mul_pos hDq (hfpos x hx)
    exact_mod_cast hh
  have hgm : ∀ x∈xs, ∀ y∈xs, x<y → g x<g y := by
    intro x hx y hy hxy
    have hh : (g x:ℚ) < (g y:ℚ) := by
      rw [hg x hx,hg y hy]
      exact mul_lt_mul_of_pos_left (hfmono x hx y hy hxy) hDq
    exact_mod_cast hh
  exact ⟨f,D,hD,g,hgp,hgm,hg⟩
