import Mathlib.Tactic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max

namespace SafeNine
-- On distinct points a nontrivial equality of equal-size sums on five
-- indices cancels to two disjoint pairs, since six surviving indices
-- are impossible. Check the three pairings on each of the five quartets.
def Q (a b c d : ℤ) : Prop :=
  a+b ≠ c+d ∧ a+c ≠ b+d ∧ a+d ≠ b+c

def Safe (A : Finset ℤ) (t w : ℤ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, ∃ e ∈ A,
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
  Q a b c d ∧ Q a b c e ∧ Q a b d e ∧ Q a c d e ∧ Q b c d e ∧
  a+b+c+d ≠ t ∧ a+b+c+e ≠ t ∧ a+b+d+e ≠ t ∧ a+c+d+e ≠ t ∧ b+c+d+e ≠ t ∧
  a+b+c+d+e=w

def Good (M : Finset ℤ) (w : ℤ) : Prop :=
  ∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M,
    a<b ∧ b<c ∧ c<d ∧ a+d ≠ b+c ∧ a+b+c+d=w

private theorem step4 {M : Finset ℤ} {a b c d : ℤ}
    (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M)
    (ab : a < b) (bc : b < c) (cd : c < d) (hne : a+d ≠ b+c) :
    Good M (a+b+c+d) := ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd,hne,rfl⟩

private theorem lift4 {A M : Finset ℤ} {p t x y : ℤ}
    (hs : M ⊆ A) (hm : ∀ a ∈ M, a%2=p) (hy : y ∈ A) (ho : y%2 ≠ p)
    (ht : t%2=0) (hx : Good M x) (hne : x ≠ t) :
    Safe A t (x+y) ∧ (x+y)%2 ≠ p := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd,ne,rfl⟩ := hx
  have pa := hm a ha
  have pb := hm b hb
  have pc := hm c hc
  have pd := hm d hd
  refine ⟨⟨a,hs ha,b,hs hb,c,hs hc,d,hs hd,y,hy,?_⟩,by omega⟩
  unfold Q
  repeat' apply And.intro
  all_goals omega

private theorem staircase {A M U C : Finset ℤ} {p t : ℤ}
    (hs : M ⊆ A) (hm : ∀ a ∈ M, a%2=p)
    (hu : U ⊆ A) (ho : ∀ a ∈ U, a%2≠p)
    (ht : t%2=0) (hc : ∀ x ∈ C, x ≠ t → Good M x)
    (hcn : 2 ≤ C.card) (hun : U.Nonempty) :
    ∃ S : Finset ℤ, C.card+U.card ≤ S.card+2 ∧ ∀ w ∈ S, Safe A t w := by
  let D := C.erase t
  have hl : C.card ≤ D.card+1 := by
    by_cases h : t ∈ C
    · unfold D; rw [Finset.card_erase_of_mem h]; omega
    · unfold D; rw [Finset.erase_eq_of_notMem h]; omega
  have hdn : D.Nonempty := Finset.card_pos.mp (by omega)
  let b := D.max' hdn
  let a := U.min' hun
  have hb : b ∈ D := D.max'_mem hdn
  have ha : a ∈ U := U.min'_mem hun
  let L := D.image (fun x => x+a)
  let R := (U.erase a).image (fun y => b+y)
  have hlc : L.card = D.card := Finset.card_image_of_injective D (show Function.Injective (fun x : ℤ => x+a) from fun _ _ h => add_right_cancel h)
  have hrc : R.card = (U.erase a).card := Finset.card_image_of_injective (U.erase a) (show Function.Injective (fun y : ℤ => b+y) from fun _ _ h => add_left_cancel h)
  have hd : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hw'
    obtain ⟨hn,hyu⟩ := Finset.mem_erase.mp hy
    have h1 : x ≤ b := D.le_max' _ hx
    have h2 : a ≤ y := U.min'_le _ hyu
    omega
  refine ⟨L ∪ R, ?_,?_⟩
  · rw [Finset.card_union_of_disjoint hd, hlc, hrc, Finset.card_erase_of_mem ha]
    omega
  · intro w hw
    rcases Finset.mem_union.mp hw with h|h
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hn,he⟩ := Finset.mem_erase.mp hx
      exact (lift4 hs hm (hu ha) (ho a ha) ht (hc x he hn) hn).1
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      have h := (Finset.mem_erase.mp hy).2
      obtain ⟨hn,he⟩ := Finset.mem_erase.mp hb
      exact (lift4 hs hm (hu h) (ho y h) ht (hc b he hn) hn).1

private theorem pack4 {M : Finset ℤ} {a b c d : ℤ}
    (ha : Good M a) (hb : Good M b) (hc : Good M c) (hd : Good M d)
    (h0 : a < b) (h1 : b < c) (h2 : c < d) :
    ∃ C : Finset ℤ, 4 ≤ C.card ∧ ∀ w ∈ C, Good M w := by
  refine ⟨{a,b,c,d},?_,?_⟩
  · rw [Finset.card_insert_of_notMem (show a ∉ ({b,c,d} : Finset ℤ) by simp <;> omega)]
    rw [Finset.card_insert_of_notMem (show b ∉ ({c,d} : Finset ℤ) by simp <;> omega)]
    rw [Finset.card_insert_of_notMem (show c ∉ ({d} : Finset ℤ) by simp <;> omega)]
    simp
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd

private theorem pack6 {M : Finset ℤ} {a b c d e f : ℤ}
    (ha : Good M a) (hb : Good M b) (hc : Good M c) (hd : Good M d) (he : Good M e) (hf : Good M f)
    (h0 : a < b) (h1 : b < c) (h2 : c < d) (h3 : d < e) (h4 : e < f) :
    ∃ C : Finset ℤ, 6 ≤ C.card ∧ ∀ w ∈ C, Good M w := by
  refine ⟨{a,b,c,d,e,f},?_,?_⟩
  · rw [Finset.card_insert_of_notMem (show a ∉ ({b,c,d,e,f} : Finset ℤ) by simp <;> omega)]
    rw [Finset.card_insert_of_notMem (show b ∉ ({c,d,e,f} : Finset ℤ) by simp <;> omega)]
    rw [Finset.card_insert_of_notMem (show c ∉ ({d,e,f} : Finset ℤ) by simp <;> omega)]
    rw [Finset.card_insert_of_notMem (show d ∉ ({e,f} : Finset ℤ) by simp <;> omega)]
    rw [Finset.card_insert_of_notMem (show e ∉ ({f} : Finset ℤ) by simp <;> omega)]
    simp
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact hf

private theorem chain6 {M : Finset ℤ} {a b c d e f : ℤ}
    (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M) (he : e ∈ M) (hf : f ∈ M)
    (h0 : a < b) (h1 : b < c) (h2 : c < d) (h3 : d < e) (h4 : e < f) :
    ∃ C : Finset ℤ, 4 ≤ C.card ∧ ∀ w ∈ C, Good M w := by
  obtain ⟨w0, g0, e0⟩ : ∃ w, Good M w ∧ (a+b+c+d ≤ w ∧ w ≤ a+b+c+e) := by
    by_cases h : a+d ≠ b+c
    · exact ⟨_, step4 ha hb hc hd (by omega) (by omega) (by omega) h, le_rfl, by omega⟩
    · exact ⟨_, step4 ha hb hc he (by omega) (by omega) (by omega) (by omega), by omega, le_rfl⟩
  obtain ⟨w1, g1, e1⟩ : ∃ w, Good M w ∧ (a+b+d+e ≤ w ∧ w ≤ a+c+d+e) := by
    by_cases h : a+e ≠ b+d
    · exact ⟨_, step4 ha hb hd he (by omega) (by omega) (by omega) h, le_rfl, by omega⟩
    · exact ⟨_, step4 ha hc hd he (by omega) (by omega) (by omega) (by omega), by omega, le_rfl⟩
  obtain ⟨w2, g2, e2⟩ : ∃ w, Good M w ∧ (b+c+d+e ≤ w ∧ w ≤ b+c+d+f) := by
    by_cases h : b+e ≠ c+d
    · exact ⟨_, step4 hb hc hd he (by omega) (by omega) (by omega) h, le_rfl, by omega⟩
    · exact ⟨_, step4 hb hc hd hf (by omega) (by omega) (by omega) (by omega), by omega, le_rfl⟩
  obtain ⟨w3, g3, e3⟩ : ∃ w, Good M w ∧ (b+c+e+f ≤ w ∧ w ≤ b+d+e+f) := by
    by_cases h : b+f ≠ c+e
    · exact ⟨_, step4 hb hc he hf (by omega) (by omega) (by omega) h, le_rfl, by omega⟩
    · exact ⟨_, step4 hb hd he hf (by omega) (by omega) (by omega) (by omega), by omega, le_rfl⟩
  exact pack4 g0 g1 g2 g3 (by omega) (by omega) (by omega) 

private theorem chain7 {M : Finset ℤ} {a b c d e f g : ℤ}
    (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M) (he : e ∈ M) (hf : f ∈ M) (hg : g ∈ M)
    (h0 : a < b) (h1 : b < c) (h2 : c < d) (h3 : d < e) (h4 : e < f) (h5 : f < g) :
    ∃ C : Finset ℤ, 6 ≤ C.card ∧ ∀ w ∈ C, Good M w := by
  obtain ⟨w0, g0, e0⟩ : ∃ w, Good M w ∧ (a+b+c+d ≤ w ∧ w ≤ a+b+c+e) := by
    by_cases h : a+d ≠ b+c
    · exact ⟨_, step4 ha hb hc hd (by omega) (by omega) (by omega) h, le_rfl, by omega⟩
    · exact ⟨_, step4 ha hb hc he (by omega) (by omega) (by omega) (by omega), by omega, le_rfl⟩
  obtain ⟨w1, g1, e1⟩ : ∃ w, Good M w ∧ (a+b+d+e ≤ w ∧ w ≤ a+c+d+e) := by
    by_cases h : a+e ≠ b+d
    · exact ⟨_, step4 ha hb hd he (by omega) (by omega) (by omega) h, le_rfl, by omega⟩
    · exact ⟨_, step4 ha hc hd he (by omega) (by omega) (by omega) (by omega), by omega, le_rfl⟩
  obtain ⟨w2, g2, e2⟩ : ∃ w, Good M w ∧ (b+c+d+e ≤ w ∧ w ≤ b+c+d+f) := by
    by_cases h : b+e ≠ c+d
    · exact ⟨_, step4 hb hc hd he (by omega) (by omega) (by omega) h, le_rfl, by omega⟩
    · exact ⟨_, step4 hb hc hd hf (by omega) (by omega) (by omega) (by omega), by omega, le_rfl⟩
  obtain ⟨w3, g3, e3⟩ : ∃ w, Good M w ∧ (b+c+e+f ≤ w ∧ w ≤ b+d+e+f) := by
    by_cases h : b+f ≠ c+e
    · exact ⟨_, step4 hb hc he hf (by omega) (by omega) (by omega) h, le_rfl, by omega⟩
    · exact ⟨_, step4 hb hd he hf (by omega) (by omega) (by omega) (by omega), by omega, le_rfl⟩
  obtain ⟨w4, g4, e4⟩ : ∃ w, Good M w ∧ (c+d+e+f ≤ w ∧ w ≤ c+d+e+g) := by
    by_cases h : c+f ≠ d+e
    · exact ⟨_, step4 hc hd he hf (by omega) (by omega) (by omega) h, le_rfl, by omega⟩
    · exact ⟨_, step4 hc hd he hg (by omega) (by omega) (by omega) (by omega), by omega, le_rfl⟩
  obtain ⟨w5, g5, e5⟩ : ∃ w, Good M w ∧ (c+d+f+g ≤ w ∧ w ≤ c+e+f+g) := by
    by_cases h : c+g ≠ d+f
    · exact ⟨_, step4 hc hd hf hg (by omega) (by omega) (by omega) h, le_rfl, by omega⟩
    · exact ⟨_, step4 hc he hf hg (by omega) (by omega) (by omega) (by omega), by omega, le_rfl⟩
  exact pack6 g0 g1 g2 g3 g4 g5 (by omega) (by omega) (by omega) (by omega) (by omega) 


private theorem fiveMajority {A M U : Finset ℤ} {p t : ℤ}
    (hs : M ⊆ A) (hm : ∀ a ∈ M, a%2=p)
    (hu : U ⊆ A) (ho : ∀ y ∈ U, y%2≠p)
    (ht : t%2=0) (hn : 4 ≤ U.card)
    {a b c d e : ℤ} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M) (he : e ∈ M)
    (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) :
    (∃ S : Finset ℤ, 5 ≤ S.card ∧ ∀ w ∈ S, Safe A t w) ∨
    (a+c=2*b ∧ b+d=2*c ∧ c+e=2*d ∧ (t=4*c+(d-c) ∨ t=4*c-(d-c))) := by
  have hun : U.Nonempty := Finset.card_pos.mp (by omega)
  by_cases h : ∃ x y, Good M x ∧ Good M y ∧ x≠t ∧ y≠t ∧ x≠y
  · left
    obtain ⟨x,y,hx,hy,hxt,hyt,hxy⟩ := h
    let C : Finset ℤ := {t,x,y}
    have hc3 : C.card = 3 := by
      unfold C
      rw [Finset.card_insert_of_notMem (show t ∉ ({x,y} : Finset ℤ) by simp <;> omega)]
      rw [Finset.card_insert_of_notMem (show x ∉ ({y} : Finset ℤ) by simp <;> omega)]
      simp
    have hC : ∀ w ∈ C, w≠t → Good M w := by
      intro w hw hn
      simp only [C,Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · contradiction
      · exact hx
      · exact hy
    obtain ⟨S,hnS,hS⟩ := staircase hs hm hu ho ht hC (by omega) hun
    exact ⟨S,by omega,hS⟩
  right
  have g0 : b+e ≠ c+d → Good M (b+c+d+e) := fun hg =>
    step4 hb hc hd he (by omega) (by omega) (by omega) hg
  have g1 : a+e ≠ c+d → Good M (a+c+d+e) := fun hg =>
    step4 ha hc hd he (by omega) (by omega) (by omega) hg
  have g2 : a+e ≠ b+d → Good M (a+b+d+e) := fun hg =>
    step4 ha hb hd he (by omega) (by omega) (by omega) hg
  have g3 : a+e ≠ b+c → Good M (a+b+c+e) := fun hg =>
    step4 ha hb hc he (by omega) (by omega) (by omega) hg
  have g4 : a+d ≠ b+c → Good M (a+b+c+d) := fun hg =>
    step4 ha hb hc hd (by omega) (by omega) (by omega) hg
  have no3 (x y z : ℤ) (gx : Good M x) (gy : Good M y) (gz : Good M z)
      (xy : y < x) (yz : z < y) : False := by
    by_cases ex : x=t
    · exact h ⟨_,_,gy,gz,by omega,by omega,by omega⟩
    by_cases ey : y=t
    · exact h ⟨_,_,gx,gz,ex,by omega,by omega⟩
    exact h ⟨_,_,gx,gy,ex,ey,by omega⟩
  have central : (a+e≠c+d ∧ a+e≠b+d) ∨ (a+e≠c+d ∧ a+e≠b+c) ∨
      (a+e≠b+d ∧ a+e≠b+c) := by omega
  have low : b+e=c+d := by
    by_contra no
    rcases central with r|r|r
    · exact no3 _ _ _ (g0 no) (g1 r.1) (g2 r.2) (by omega) (by omega)
    · exact no3 _ _ _ (g0 no) (g1 r.1) (g3 r.2) (by omega) (by omega)
    · exact no3 _ _ _ (g0 no) (g2 r.1) (g3 r.2) (by omega) (by omega)
  have high : a+d=b+c := by
    by_contra no
    rcases central with r|r|r
    · exact no3 _ _ _ (g1 r.1) (g2 r.2) (g4 no) (by omega) (by omega)
    · exact no3 _ _ _ (g1 r.1) (g3 r.2) (g4 no) (by omega) (by omega)
    · exact no3 _ _ _ (g2 r.1) (g3 r.2) (g4 no) (by omega) (by omega)
  clear central
  have h1 := g1 (by omega)
  have h3 := g3 (by omega)
  have middle : a+e=b+d := by
    by_contra no
    exact no3 _ _ _ h1 (g2 no) h3 (by omega) (by omega)
  have ht' : a+c+d+e=t ∨ a+b+c+e=t := by
    by_contra no
    exact h ⟨_,_,h1,h3,by omega,by omega,by omega⟩
  omega

noncomputable def countAF (a b c d e : ℝ) : ℕ :=
  (if b+e ≠ c+d then 1 else 0) +
  (if a+e ≠ c+d then 1 else 0) +
  (if a+e ≠ b+d then 1 else 0) +
  (if a+e ≠ b+c then 1 else 0) +
  (if a+d ≠ b+c then 1 else 0)

theorem rigidity (a b c d e : ℝ) (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) :
    countAF a b c d e = 2 ↔ a+c=2*b ∧ b+d=2*c ∧ c+e=2*d := by
  constructor
  · intro hc
    unfold countAF at hc
    split_ifs at hc <;> norm_num at hc
    all_goals simp only [ne_eq,not_not] at *
    all_goals exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h1,h2,h3⟩
    have he1 : b+e=c+d := by linarith
    have he2 : a+e≠c+d := by linarith
    have he3 : a+e=b+d := by linarith
    have he4 : a+e≠b+c := by linarith
    have he5 : a+d=b+c := by linarith
    unfold countAF
    rw [if_neg (not_not.mpr he1), if_pos he2, if_neg (not_not.mpr he3),
      if_pos he4, if_neg (not_not.mpr he5)]


def ok2 (t x y u v : ℤ) : Prop := Q x y u v ∧ x+y+u+v ≠ t

private theorem threeTwo {A : Finset ℤ} {p t a b c u v : ℤ}
    (ha : a∈A) (hb : b∈A) (hc : c∈A) (hu : u∈A) (hv : v∈A)
    (pa : a%2=p) (pb : b%2=p) (pc : c%2=p) (pu : u%2≠p) (pv : v%2≠p)
    (ht : t%2=0) (ab : a≠b) (ac : a≠c) (bc : b≠c) (uv : u≠v)
    (o1 : ok2 t a b u v) (o2 : ok2 t a c u v) (o3 : ok2 t b c u v) :
    ∃ w, Safe A t w ∧ w%2=p := by
  refine ⟨a+b+c+u+v,⟨a,ha,b,hb,c,hc,u,hu,v,hv,
    ab,ac,by omega,by omega,bc,by omega,by omega,by omega,by omega,uv,
    ?_,?_,o1.1,o2.1,o3.1,by omega,by omega,o1.2,o2.2,o3.2,rfl⟩,by omega⟩
  all_goals unfold Q; exact ⟨by omega,by omega,by omega⟩

def trip (t a b c u v : ℤ) : Prop :=
  ok2 t a b u v ∧ ok2 t a c u v ∧ ok2 t b c u v

private theorem forceGap {c h u v : ℤ} (hh : h≠0) (huv : u≠v)
    (noA : ¬trip (4*c+h) (c-2*h) (c-h) c u v)
    (noB : ¬trip (4*c+h) (c-h) c (c+h) u v)
    (noD : ¬trip (4*c+h) (c-h) (c+h) (c+2*h) u v) :
    v-u=h ∨ v-u= -h ∨ v-u=2*h ∨ v-u= -2*h ∨
      ((v-u=3*h ∨ v-u= -3*h) ∧ (u+v=2*c-h ∨ u+v=2*c+2*h)) := by
  by_cases close : v-u=h ∨ v-u= -h ∨ v-u=2*h ∨ v-u= -2*h
  · rcases close with r|r|r|r <;> omega
  right; right; right; right
  have ex : u+v=2*c-h ∨ u+v=2*c+2*h := by
    by_contra hx
    by_cases lo : u+v=2*c-3*h ∨ u+v=2*c-2*h ∨ u+v=2*c+3*h ∨ u+v=2*c+4*h
    · apply noB
      unfold trip ok2 Q
      repeat' apply And.intro
      all_goals omega
    · apply noA
      unfold trip ok2 Q
      repeat' apply And.intro
      all_goals omega
  refine ⟨?_,ex⟩
  by_contra far
  apply noD
  unfold trip ok2 Q
  repeat' apply And.intro
  all_goals omega

private theorem endGap {p c h u v w z : ℤ}
    (hh : h≠0) (he : h%2=0) (hc : c%2=p) (hu : u%2≠p)
    (uv : u<v) (vw : v<w) (wz : w<z)
    (h1 : h ≤ v-u ∧ -h ≤ v-u)
    (h2 : h ≤ w-v ∧ -h ≤ w-v)
    (h3 : h ≤ z-w ∧ -h ≤ z-w)
    (extreme : z-u=h ∨ z-u= -h ∨ z-u=2*h ∨ z-u= -2*h ∨
      ((z-u=3*h ∨ z-u= -3*h) ∧ (u+z=2*c-h ∨ u+z=2*c+2*h))) :
    trip (4*c+h) (c-2*h) (c-h) (c+2*h) v z ∨
    trip (4*c+h) (c-2*h) (c-h) (c+2*h) u w := by
  have center : u+z=2*c+2*h := by omega
  by_cases hp : 0<h
  · left
    have e1 : 2*v = 2*c+h := by omega
    have e2 : 2*z = 2*c+5*h := by omega
    clear extreme h1 h2 h3
    unfold trip ok2 Q
    repeat' apply And.intro
    all_goals omega
  · right
    have e1 : 2*w = 2*c+h := by omega
    have e2 : 2*u = 2*c+5*h := by omega
    clear extreme h1 h2 h3
    unfold trip ok2 Q
    repeat' apply And.intro
    all_goals omega

private theorem apFive {A M U : Finset ℤ} {p c h : ℤ}
    (hs : M ⊆ A) (hm : ∀ a ∈ M, a%2=p)
    (hu : U ⊆ A) (ho : ∀ y ∈ U, y%2≠p)
    (hh : h≠0) (ha : c-2*h ∈ M) (hb : c-h ∈ M)
    (hc : c ∈ M) (hd : c+h ∈ M) (he : c+2*h ∈ M)
    {u v w z : ℤ} (hU : u ∈ U) (hV : v ∈ U) (hW : w ∈ U) (hZ : z ∈ U)
    (uv : u<v) (vw : v<w) (wz : w<z) (hn : 4 ≤ U.card) :
    ∃ S : Finset ℤ, 5 ≤ S.card ∧ ∀ y ∈ S, Safe A (4*c+h) y := by
  have pc := hm c hc
  have ph := hm _ hd
  have hp : h%2=0 := by omega
  have ht : (4*c+h)%2=0 := by omega
  have rescue : ∃ y, Safe A (4*c+h) y ∧ y%2=p := by
    by_contra no
    have forbid {a b f x y : ℤ} (ra : a∈M) (rb : b∈M) (rf : f∈M)
        (rx : x∈U) (ry : y∈U) (ab : a≠b) (af : a≠f) (bf : b≠f) (xy : x≠y) :
        ¬trip (4*c+h) a b f x y := by
      intro tr
      exact no (threeTwo (hs ra) (hs rb) (hs rf) (hu rx) (hu ry) (hm _ ra) (hm _ rb)
        (hm _ rf) (ho _ rx) (ho _ ry) ht ab af bf xy tr.1 tr.2.1 tr.2.2)
    have gaps {x y : ℤ} (hx : x∈U) (hy : y∈U) (hxy : x<y) :=
      forceGap (c:=c) hh hxy.ne
        (forbid ha hb hc hx hy (by omega) (by omega) (by omega) hxy.ne)
        (forbid hb hc hd hx hy (by omega) (by omega) (by omega) hxy.ne)
        (forbid hb hd he hx hy (by omega) (by omega) (by omega) hxy.ne)
    have dist {x y : ℤ} (hx : x∈U) (hy : y∈U) (hxy : x<y) :
        h ≤ y-x ∧ -h ≤ y-x := by
      have := gaps hx hy hxy
      omega
    have alt := endGap hh hp pc (ho _ hU) uv vw wz (dist hU hV uv)
      (dist hV hW vw) (dist hW hZ wz) (gaps hU hZ (by omega))
    rcases alt with h1|h2
    · exact forbid ha hb he hV hZ (by omega) (by omega) (by omega) (by omega) h1
    · exact forbid ha hb he hU hW (by omega) (by omega) (by omega) (by omega) h2
  have good : Good M (4*c-h) := by
    by_cases hx : 0<h
    · exact ⟨_,ha,_,hb,_,hc,_,he,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨_,he,_,hc,_,hb,_,ha,by omega,by omega,by omega,by omega,by omega⟩
  have fp {x} (hx : x∈U) := lift4 hs hm (hu hx) (ho x hx) ht good (by omega)
  obtain ⟨y,hy,py⟩ := rescue
  let L := U.image (fun x => 4*c-h+x)
  have hL : L.card=U.card := Finset.card_image_of_injective U (show Function.Injective (fun x : ℤ => 4*c-h+x) from fun _ _ h => add_left_cancel h)
  have lk (q) (hq : q∈L) : Safe A (4*c+h) q ∧ q%2≠p := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    exact fp hx
  have hyL : y∉L := fun e => (lk y e).2 py
  refine ⟨insert y L,by rw [Finset.card_insert_of_notMem hyL]; omega,?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl|e
  · exact hy
  · exact (lk q e).1


private theorem pick4 (M : Finset ℤ) (hn : 4 ≤ M.card) :
    ∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, a<b ∧ b<c ∧ c<d := by
  let f := M.orderEmbOfFin (rfl : M.card=M.card)
  refine ⟨f ⟨0,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨1,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨2,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨3,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,?_⟩
  exact ⟨f.strictMono (show (⟨0,by omega⟩ : Fin M.card) < ⟨1,by omega⟩ by change (0 : ℕ) < 1; decide),
    f.strictMono (show (⟨1,by omega⟩ : Fin M.card) < ⟨2,by omega⟩ by change (1 : ℕ) < 2; decide),
    f.strictMono (show (⟨2,by omega⟩ : Fin M.card) < ⟨3,by omega⟩ by change (2 : ℕ) < 3; decide)⟩

private theorem pick5 (M : Finset ℤ) (hn : 5 ≤ M.card) :
    ∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, ∃ e ∈ M, a<b ∧ b<c ∧ c<d ∧ d<e := by
  let f := M.orderEmbOfFin (rfl : M.card=M.card)
  refine ⟨f ⟨0,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨1,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨2,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨3,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨4,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,?_⟩
  exact ⟨f.strictMono (show (⟨0,by omega⟩ : Fin M.card) < ⟨1,by omega⟩ by change (0 : ℕ) < 1; decide),
    f.strictMono (show (⟨1,by omega⟩ : Fin M.card) < ⟨2,by omega⟩ by change (1 : ℕ) < 2; decide),
    f.strictMono (show (⟨2,by omega⟩ : Fin M.card) < ⟨3,by omega⟩ by change (2 : ℕ) < 3; decide),
    f.strictMono (show (⟨3,by omega⟩ : Fin M.card) < ⟨4,by omega⟩ by change (3 : ℕ) < 4; decide)⟩

private theorem pick6 (M : Finset ℤ) (hn : 6 ≤ M.card) :
    ∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, ∃ e ∈ M, ∃ f ∈ M, a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f := by
  let f := M.orderEmbOfFin (rfl : M.card=M.card)
  refine ⟨f ⟨0,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨1,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨2,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨3,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨4,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨5,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,?_⟩
  exact ⟨f.strictMono (show (⟨0,by omega⟩ : Fin M.card) < ⟨1,by omega⟩ by change (0 : ℕ) < 1; decide),
    f.strictMono (show (⟨1,by omega⟩ : Fin M.card) < ⟨2,by omega⟩ by change (1 : ℕ) < 2; decide),
    f.strictMono (show (⟨2,by omega⟩ : Fin M.card) < ⟨3,by omega⟩ by change (2 : ℕ) < 3; decide),
    f.strictMono (show (⟨3,by omega⟩ : Fin M.card) < ⟨4,by omega⟩ by change (3 : ℕ) < 4; decide),
    f.strictMono (show (⟨4,by omega⟩ : Fin M.card) < ⟨5,by omega⟩ by change (4 : ℕ) < 5; decide)⟩

private theorem pick7 (M : Finset ℤ) (hn : 7 ≤ M.card) :
    ∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, ∃ e ∈ M, ∃ f ∈ M, ∃ g ∈ M, a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g := by
  let f := M.orderEmbOfFin (rfl : M.card=M.card)
  refine ⟨f ⟨0,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨1,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨2,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨3,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨4,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨5,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,
    f ⟨6,by omega⟩,Finset.orderEmbOfFin_mem M rfl _,?_⟩
  exact ⟨f.strictMono (show (⟨0,by omega⟩ : Fin M.card) < ⟨1,by omega⟩ by change (0 : ℕ) < 1; decide),
    f.strictMono (show (⟨1,by omega⟩ : Fin M.card) < ⟨2,by omega⟩ by change (1 : ℕ) < 2; decide),
    f.strictMono (show (⟨2,by omega⟩ : Fin M.card) < ⟨3,by omega⟩ by change (2 : ℕ) < 3; decide),
    f.strictMono (show (⟨3,by omega⟩ : Fin M.card) < ⟨4,by omega⟩ by change (3 : ℕ) < 4; decide),
    f.strictMono (show (⟨4,by omega⟩ : Fin M.card) < ⟨5,by omega⟩ by change (4 : ℕ) < 5; decide),
    f.strictMono (show (⟨5,by omega⟩ : Fin M.card) < ⟨6,by omega⟩ by change (5 : ℕ) < 6; decide)⟩


private theorem majority {A M U : Finset ℤ} {p t : ℤ}
    (hs : M ⊆ A) (hm : ∀ a ∈ M, a%2=p)
    (hu : U ⊆ A) (ho : ∀ y ∈ U, y%2≠p)
    (ht : t%2=0) (hun : U.Nonempty) (hn : 5 ≤ M.card) (htot : M.card+U.card=9) :
    ∃ S : Finset ℤ, 5 ≤ S.card ∧ ∀ w ∈ S, Safe A t w := by
  have hUn := Finset.card_pos.mpr hun
  by_cases h7 : 7 ≤ M.card
  · obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,g,hg,ab,bc,cd,de,ef,fg⟩ := pick7 M h7
    obtain ⟨C,hC,hgC⟩ := chain7 ha hb hc hd he hf hg ab bc cd de ef fg
    obtain ⟨S,hnS,hS⟩ := staircase hs hm hu ho ht (C:=C) (fun x h _ => hgC x h) (by omega) hun
    exact ⟨S,by omega,hS⟩
  by_cases h6 : 6 ≤ M.card
  · obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,ab,bc,cd,de,ef⟩ := pick6 M h6
    obtain ⟨C,hC,hgC⟩ := chain6 ha hb hc hd he hf ab bc cd de ef
    obtain ⟨S,hnS,hS⟩ := staircase hs hm hu ho ht (C:=C) (fun x h _ => hgC x h) (by omega) hun
    exact ⟨S,by omega,hS⟩
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,ab,bc,cd,de⟩ := pick5 M hn
  have h4 : 4 ≤ U.card := by omega
  rcases fiveMajority hs hm hu ho ht h4 ha hb hc hd he ab bc cd de with h | ⟨h1,h2,h3,htc⟩
  · exact h
  obtain ⟨u,hU,v,hV,w,hW,z,hZ,uv,vw,wz⟩ := pick4 U h4
  rcases htc with ht1 | ht2
  · rw [ht1]
    exact apFive (c:=c) (h:=d-c) hs hm hu ho (by omega)
      (by rwa [show c-2*(d-c)=a by omega]) (by rwa [show c-(d-c)=b by omega]) hc
      (by rwa [show c+(d-c)=d by omega]) (by rwa [show c+2*(d-c)=e by omega])
      hU hV hW hZ uv vw wz h4
  · rw [show t=4*c+(c-d) by omega]
    exact apFive (c:=c) (h:=c-d) hs hm hu ho (by omega)
      (by rwa [show c-2*(c-d)=e by omega]) (by rwa [show c-(c-d)=d by omega]) hc
      (by rwa [show c+(c-d)=b by omega]) (by rwa [show c+2*(c-d)=a by omega])
      hU hV hW hZ uv vw wz h4

theorem main (A : Finset ℤ) (t : ℤ) (h9 : A.card=9)
    (ev : ∃ x ∈ A, x%2=0) (od : ∃ x ∈ A, x%2=1) (ht : t%2=0) :
    ∃ S : Finset ℤ, 5 ≤ S.card ∧ ∀ w ∈ S, Safe A t w := by
  let E := A.filter (fun x => x%2=0)
  let O := A.filter (fun x => x%2=1)
  have hs : E ⊆ A := Finset.filter_subset _ _
  have hu : O ⊆ A := Finset.filter_subset _ _
  have he (x) (hx : x ∈ E) : x%2=0 := (Finset.mem_filter.mp hx).2
  have ho (x) (hx : x ∈ O) : x%2=1 := (Finset.mem_filter.mp hx).2
  have hd : Disjoint E O := Finset.disjoint_left.mpr fun x h k =>
    by have h1 := he x h; have h2 := ho x k; omega
  have heq : E ∪ O = A := by
    ext x
    simp only [E,O,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hx
      rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
  have hsum : E.card + O.card = 9 := by
    rw [← Finset.card_union_of_disjoint hd,heq,h9]
  obtain ⟨x,hx,hxe⟩ := ev
  obtain ⟨y,hy,hyo⟩ := od
  by_cases h5 : 5 ≤ E.card
  · exact majority hs he hu (fun i hi => by have := ho i hi; omega) ht
      ⟨y,Finset.mem_filter.mpr ⟨hy,hyo⟩⟩ h5 hsum
  · exact majority hu ho hs (fun i hi => by have := he i hi; omega) ht
      ⟨x,Finset.mem_filter.mpr ⟨hx,hxe⟩⟩ (by omega) (by omega)
end SafeNine

theorem mixedParityEvenFive :
    (∀ (A : Finset ℤ) (t : ℤ), A.card=9 →
      (∃ x ∈ A, x%2=0) → (∃ x ∈ A, x%2=1) → t%2=0 →
       ∃ S : Finset ℤ, 5 ≤ S.card ∧ ∀ w ∈ S,
         ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, ∃ e ∈ A,
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
  (a+b≠c+d ∧ a+c≠b+d ∧ a+d≠b+c) ∧ (a+b≠c+e ∧ a+c≠b+e ∧ a+e≠b+c) ∧ (a+b≠d+e ∧ a+d≠b+e ∧ a+e≠b+d) ∧ (a+c≠d+e ∧ a+d≠c+e ∧ a+e≠c+d) ∧ (b+c≠d+e ∧ b+d≠c+e ∧ b+e≠c+d) ∧
  a+b+c+d ≠ t ∧ a+b+c+e ≠ t ∧ a+b+d+e ≠ t ∧ a+c+d+e ≠ t ∧ b+c+d+e ≠ t ∧
  a+b+c+d+e=w) ∧
    (∀ a b c d e : ℝ, a<b → b<c → c<d → d<e →
      ((  (if b+e ≠ c+d then 1 else 0) +
  (if a+e ≠ c+d then 1 else 0) +
  (if a+e ≠ b+d then 1 else 0) +
  (if a+e ≠ b+c then 1 else 0) +
  (if a+d ≠ b+c then 1 else 0) : ℕ) = 2 ↔ a+c=2*b ∧ b+d=2*c ∧ c+e=2*d)) := by
  exact ⟨SafeNine.main, SafeNine.rigidity⟩
