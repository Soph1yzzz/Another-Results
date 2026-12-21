import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

private theorem avoid_three (r s v : ℤ) (hr : 0<r) (hrs : r<s) (hv : 0<v) :
    ∃ u : ℤ, (u=r ∨ u=s ∨ u=r+s) ∧ u≠v ∧ u≠2*v ∧ 2*u≠v := by
  by_cases h1 : r≠v ∧ r≠2*v ∧ 2*r≠v
  · exact ⟨r,Or.inl rfl,h1⟩
  by_cases h2 : s≠v ∧ s≠2*v ∧ 2*s≠v
  · exact ⟨s,Or.inr (Or.inl rfl),h2⟩
  by_cases h3 : r+s≠v ∧ r+s≠2*v ∧ 2*(r+s)≠v
  · exact ⟨r+s,Or.inr (Or.inr rfl),h3⟩
  omega

private theorem even_sym (u v g : ℤ) (hu : u%2=0) (hv : v%2=0) (hg : g%2=1) :
    ∀ x y : ℤ, (x = -u ∨ x = 0 ∨ x = u) →
        (y = g-v ∨ y = g ∨ y = g+v) → x ≠ y := by
  intro x y hx hy
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> omega

private theorem odd_sym (u v g : ℤ) (hu : u%2=1) (hv : v%2=1) (hg : g%2=1)
    (hup : 0<u) (hvp : 0<v) (hgp : 0<g) (hug : u≠g) (hvg : v≠g) :
    ∀ x y : ℤ, (x = -u ∨ x = 0 ∨ x = u) →
        (y = g-v ∨ y = g ∨ y = g+v) → x ≠ y := by
  intro x y hx hy
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> omega

private theorem even_member (r s : ℤ) (hr : 0<r) (hs : 0<s) :
    ∃ v : ℤ, (v=r ∨ v=s ∨ v=r+s) ∧ 0<v ∧ v%2=0 := by
  by_cases h1 : r%2=0
  · exact ⟨r,Or.inl rfl,hr,h1⟩
  by_cases h2 : s%2=0
  · exact ⟨s,Or.inr (Or.inl rfl),hs,h2⟩
  exact ⟨r+s,Or.inr (Or.inr rfl),by omega,by omega⟩

private theorem odd_members (r s : ℤ) (hr : 0<r) (hrs : r<s)
    (h : ¬ (r%2=0 ∧ s%2=0)) :
    ∃ a b : ℤ, 0<a ∧ a<b ∧ a%2=1 ∧ b%2=1 ∧
      ((a=r ∧ b=s) ∨ (a=r ∧ b=r+s) ∨ (a=s ∧ b=r+s)) := by
  by_cases h1 : r%2=0
  · exact ⟨s,r+s,by omega,by omega,by omega,by omega,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  by_cases h2 : s%2=0
  · exact ⟨r,r+s,hr,by omega,by omega,by omega,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  exact ⟨r,s,hr,hrs,by omega,by omega,Or.inl ⟨rfl,rfl⟩⟩

private theorem pair_choice (a b c d g : ℤ) (hab : a<b) (hcd : c<d) :
    (∃ u v : ℤ, (u=a ∨ u=b) ∧ (v=c ∨ v=d) ∧ u≠v ∧ u≠g ∧ v≠g) ∨
    (a=c ∧ b=d ∧ (a=g ∨ b=g)) := by
  by_cases h1 : a≠c ∧ a≠g ∧ c≠g
  · exact Or.inl ⟨a,c,Or.inl rfl,Or.inl rfl,h1⟩
  by_cases h2 : a≠d ∧ a≠g ∧ d≠g
  · exact Or.inl ⟨a,d,Or.inl rfl,Or.inr rfl,h2⟩
  by_cases h3 : b≠c ∧ b≠g ∧ c≠g
  · exact Or.inl ⟨b,c,Or.inr rfl,Or.inl rfl,h3⟩
  by_cases h4 : b≠d ∧ b≠g ∧ d≠g
  · exact Or.inl ⟨b,d,Or.inr rfl,Or.inr rfl,h4⟩
  exact Or.inr (by omega)

theorem hex_radius_dichotomy (r s p q g : ℤ)
    (hr : 0 < r) (hrs : r < s) (hp : 0 < p) (hpq : p < q) (hg : 0 < g)
    (hgo : g % 2 = 1) :
    (∃ u v : ℤ, (u = r ∨ u = s ∨ u = r+s) ∧
      (v = p ∨ v = q ∨ v = p+q) ∧
      u ≠ v ∧ u ≠ 2*v ∧ 2*u ≠ v ∧
      (∀ x y : ℤ, (x = -u ∨ x = 0 ∨ x = u) →
        (y = g-v ∨ y = g ∨ y = g+v) → x ≠ y)) ∨
    ((r+s = p ∨ r+s = q ∨ r+s = p+q) ∨
      (p+q = r ∨ p+q = s ∨ p+q = r+s)) := by
  by_cases hR : r%2=0 ∧ s%2=0
  · obtain ⟨v,hv,hvp,hve⟩ := even_member p q hp (by omega)
    obtain ⟨u,hu,hd1,hd2,hd3⟩ := avoid_three r s v hr hrs hvp
    have hue : u%2=0 := by rcases hu with h|h|h <;> omega
    exact Or.inl ⟨u,v,hu,hv,hd1,hd2,hd3,even_sym u v g hue hve hgo⟩
  by_cases hS : p%2=0 ∧ q%2=0
  · obtain ⟨u,hu,hup,hue⟩ := even_member r s hr (by omega)
    obtain ⟨v,hv,hd1,hd2,hd3⟩ := avoid_three p q u hp hpq hup
    have hve : v%2=0 := by rcases hv with h|h|h <;> omega
    exact Or.inl ⟨u,v,hu,hv,by omega,by omega,by omega,even_sym u v g hue hve hgo⟩
  obtain ⟨a,b,ha,hab,hao,hbo,hAB⟩ := odd_members r s hr hrs hR
  obtain ⟨c,d,hc,hcd,hco,hdo,hCD⟩ := odd_members p q hp hpq hS
  rcases pair_choice a b c d g hab hcd with h | h
  · obtain ⟨u,v,hu,hv,hd,hug,hvg⟩ := h
    have huM : u=r ∨ u=s ∨ u=r+s := by
      rcases hAB with h1|h1|h1 <;> rcases hu with h2|h2 <;> omega
    have hvM : v=p ∨ v=q ∨ v=p+q := by
      rcases hCD with h1|h1|h1 <;> rcases hv with h2|h2 <;> omega
    have huo : u%2=1 := by rcases hu with h|h <;> omega
    have hvo : v%2=1 := by rcases hv with h|h <;> omega
    have hup : 0<u := by rcases hu with h|h <;> omega
    have hvp : 0<v := by rcases hv with h|h <;> omega
    exact Or.inl ⟨u,v,huM,hvM,hd,by omega,by omega,odd_sym u v g huo hvo hgo hup hvp hg hug hvg⟩
  · obtain ⟨hac,hbd,_⟩ := h
    exact Or.inr (by rcases hAB with h1|h1|h1 <;> rcases hCD with h2|h2|h2 <;> omega)


theorem parity_hex_compatible_triples (r s p q g : ℤ)
    (hr : 0 < r) (hrs : r < s) (hp : 0 < p) (hpq : p < q) (hg : 0 < g)
    (hgo : g % 2 = 1) :
    ∃ a b c d e f : ℤ, a<b ∧ b<c ∧ d<e ∧ e<f ∧
      (∀ x : ℤ, (x=a ∨ x=b ∨ x=c) →
        x=0 ∨ x=2*r ∨ x= -2*r ∨ x=2*s ∨ x= -2*s ∨ x=2*(r+s) ∨ x= -2*(r+s)) ∧
      (∀ x : ℤ, (x=d ∨ x=e ∨ x=f) →
        x=g ∨ x=g+2*p ∨ x=g-2*p ∨ x=g+2*q ∨ x=g-2*q ∨ x=g+2*(p+q) ∨ x=g-2*(p+q)) ∧
      (∀ x y : ℤ, (x=a+b ∨ x=a+c ∨ x=b+c) →
        (y=d+e ∨ y=d+f ∨ y=e+f) → x≠y) ∧
      (∀ x y : ℤ, (x=b-a ∨ x=c-a ∨ x=c-b) →
        (y=e-d ∨ y=f-d ∨ y=f-e) → x≠y) := by
  rcases hex_radius_dichotomy r s p q g hr hrs hp hpq hg hgo with h | h
  · obtain ⟨u,v,hu,hv,hd1,hd2,hd3,hs⟩ := h
    have hup : 0<u := by rcases hu with h|h|h <;> omega
    have hvp : 0<v := by rcases hv with h|h|h <;> omega
    refine ⟨-2*u,0,2*u,g-2*v,g,g+2*v,by omega,by omega,by omega,by omega,?_,?_,?_,?_⟩
    · intro x hx
      rcases hx with hx|hx|hx <;> rcases hu with h|h|h <;> omega
    · intro x hx
      rcases hx with hx|hx|hx <;> rcases hv with h|h|h <;> omega
    · intro x y hx hy he
      have h1 : x/2 = -u ∨ x/2=0 ∨ x/2=u := by rcases hx with h|h|h <;> omega
      have h2 : y/2 = g-v ∨ y/2=g ∨ y/2=g+v := by rcases hy with h|h|h <;> omega
      exact hs (x/2) (y/2) h1 h2 (by rw [he])
    · intro x y hx hy
      rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> omega
  · rcases h with h | h
    · refine ⟨-2*(r+s),-2*s,-2*r,g-2*(r+s),g,g+2*(r+s),
        by omega,by omega,by omega,by omega,?_,?_,?_,?_⟩
      · intro x hx
        rcases hx with hx|hx|hx <;> omega
      · intro x hx
        rcases hx with hx|hx|hx <;> rcases h with h|h|h <;> omega
      · intro x y hx hy
        rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> omega
      · intro x y hx hy
        rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> omega
    · refine ⟨-2*(p+q),0,2*(p+q),g+2*p,g+2*q,g+2*(p+q),
        by omega,by omega,by omega,by omega,?_,?_,?_,?_⟩
      · intro x hx
        rcases hx with hx|hx|hx <;> rcases h with h|h|h <;> omega
      · intro x hx
        rcases hx with hx|hx|hx <;> omega
      · intro x y hx hy
        rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> omega
      · intro x y hx hy
        rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> omega
