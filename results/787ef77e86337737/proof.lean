theorem greedy_saturation_exact_cone (a b c d e f : Int)
    (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d) (he : d < e) (hf : e < f) :
    (∀ i : Fin 56, i.val ∉ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) →
      (fun v l => -l < v ∧ v < l)
        (([-a-b+c,-a-b+d,-a-c+d,-b-c+d,-a-b+e,-a-c+e,-b-c+e,-a-d+e,-b-d+e,-c-d+e,-a-b-c-d+e,a-b-c-d+e,-a+b-c-d+e,a+b-c-d+e,-a-b+c-d+e,-a-b-c+d+e,-a-b+f,-a-c+f,-b-c+f,-a-d+f,-b-d+f,-c-d+f,-a-b-c-d+f,a-b-c-d+f,-a+b-c-d+f,a+b-c-d+f,-a-b+c-d+f,-a-b-c+d+f,-a-e+f,-b-e+f,-c-e+f,-a-b-c-e+f,a-b-c-e+f,-a+b-c-e+f,a+b-c-e+f,-a-b+c-e+f,-a-b-c+e+f,-d-e+f,-a-b-d-e+f,a-b-d-e+f,-a+b-d-e+f,a+b-d-e+f,-a-b+d-e+f,-a-b-d+e+f,-a-c-d-e+f,a-c-d-e+f,-a+c-d-e+f,a+c-d-e+f,-a-c+d-e+f,-a-c-d+e+f,-b-c-d-e+f,b-c-d-e+f,-b+c-d-e+f,b+c-d-e+f,-b-c+d-e+f,-b-c-d+e+f] : List Int)[i.val]?.getD 0)
        (([a,a,a,b,a,a,b,a,b,c,a,a,a,a,a,a,a,a,b,a,b,c,a,a,a,a,a,a,a,b,c,a,a,a,a,a,a,d,a,a,a,a,a,a,a,a,a,a,a,a,b,b,b,b,b,b] : List Int)[i.val]?.getD 0)) ↔
    b + c + d < 2 * a + e ∧ c + d + e < 2 * a + f ∧ e + f < 2 * a + b + c := by
  constructor
  · intro h
    have h11 := h ⟨11, by decide⟩ (by decide)
    have h45 := h ⟨45, by decide⟩ (by decide)
    have h36 := h ⟨36, by decide⟩ (by decide)
    change -a < a - b - c - d + e ∧ a - b - c - d + e < a at h11
    change -a < a - c - d - e + f ∧ a - c - d - e + f < a at h45
    change -a < -a - b - c + e + f ∧ -a - b - c + e + f < a at h36
    omega
  · rintro ⟨h1, h2, h3⟩ ⟨n, hn⟩ hi
    match n, hn, hi with
    | 0, _, _ => change -a < -a-b+c ∧ -a-b+c < a; omega
    | 1, _, _ => change -a < -a-b+d ∧ -a-b+d < a; omega
    | 2, _, _ => change -a < -a-c+d ∧ -a-c+d < a; omega
    | 3, _, _ => change -b < -b-c+d ∧ -b-c+d < b; omega
    | 4, _, _ => change -a < -a-b+e ∧ -a-b+e < a; omega
    | 5, _, _ => change -a < -a-c+e ∧ -a-c+e < a; omega
    | 6, _, _ => change -b < -b-c+e ∧ -b-c+e < b; omega
    | 7, _, _ => change -a < -a-d+e ∧ -a-d+e < a; omega
    | 8, _, _ => change -b < -b-d+e ∧ -b-d+e < b; omega
    | 9, _, _ => change -c < -c-d+e ∧ -c-d+e < c; omega
    | 10, _, hi => exact False.elim (hi (show 10 ∈ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) by decide))
    | 11, _, _ => change -a < a-b-c-d+e ∧ a-b-c-d+e < a; omega
    | 12, _, _ => change -a < -a+b-c-d+e ∧ -a+b-c-d+e < a; omega
    | 13, _, hi => exact False.elim (hi (show 13 ∈ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) by decide))
    | 14, _, _ => change -a < -a-b+c-d+e ∧ -a-b+c-d+e < a; omega
    | 15, _, _ => change -a < -a-b-c+d+e ∧ -a-b-c+d+e < a; omega
    | 16, _, _ => change -a < -a-b+f ∧ -a-b+f < a; omega
    | 17, _, _ => change -a < -a-c+f ∧ -a-c+f < a; omega
    | 18, _, _ => change -b < -b-c+f ∧ -b-c+f < b; omega
    | 19, _, _ => change -a < -a-d+f ∧ -a-d+f < a; omega
    | 20, _, _ => change -b < -b-d+f ∧ -b-d+f < b; omega
    | 21, _, _ => change -c < -c-d+f ∧ -c-d+f < c; omega
    | 22, _, hi => exact False.elim (hi (show 22 ∈ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) by decide))
    | 23, _, _ => change -a < a-b-c-d+f ∧ a-b-c-d+f < a; omega
    | 24, _, _ => change -a < -a+b-c-d+f ∧ -a+b-c-d+f < a; omega
    | 25, _, hi => exact False.elim (hi (show 25 ∈ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) by decide))
    | 26, _, _ => change -a < -a-b+c-d+f ∧ -a-b+c-d+f < a; omega
    | 27, _, _ => change -a < -a-b-c+d+f ∧ -a-b-c+d+f < a; omega
    | 28, _, _ => change -a < -a-e+f ∧ -a-e+f < a; omega
    | 29, _, _ => change -b < -b-e+f ∧ -b-e+f < b; omega
    | 30, _, _ => change -c < -c-e+f ∧ -c-e+f < c; omega
    | 31, _, hi => exact False.elim (hi (show 31 ∈ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) by decide))
    | 32, _, _ => change -a < a-b-c-e+f ∧ a-b-c-e+f < a; omega
    | 33, _, _ => change -a < -a+b-c-e+f ∧ -a+b-c-e+f < a; omega
    | 34, _, hi => exact False.elim (hi (show 34 ∈ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) by decide))
    | 35, _, _ => change -a < -a-b+c-e+f ∧ -a-b+c-e+f < a; omega
    | 36, _, _ => change -a < -a-b-c+e+f ∧ -a-b-c+e+f < a; omega
    | 37, _, _ => change -d < -d-e+f ∧ -d-e+f < d; omega
    | 38, _, hi => exact False.elim (hi (show 38 ∈ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) by decide))
    | 39, _, _ => change -a < a-b-d-e+f ∧ a-b-d-e+f < a; omega
    | 40, _, _ => change -a < -a+b-d-e+f ∧ -a+b-d-e+f < a; omega
    | 41, _, hi => exact False.elim (hi (show 41 ∈ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) by decide))
    | 42, _, _ => change -a < -a-b+d-e+f ∧ -a-b+d-e+f < a; omega
    | 43, _, _ => change -a < -a-b-d+e+f ∧ -a-b-d+e+f < a; omega
    | 44, _, hi => exact False.elim (hi (show 44 ∈ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) by decide))
    | 45, _, _ => change -a < a-c-d-e+f ∧ a-c-d-e+f < a; omega
    | 46, _, _ => change -a < -a+c-d-e+f ∧ -a+c-d-e+f < a; omega
    | 47, _, hi => exact False.elim (hi (show 47 ∈ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) by decide))
    | 48, _, _ => change -a < -a-c+d-e+f ∧ -a-c+d-e+f < a; omega
    | 49, _, _ => change -a < -a-c-d+e+f ∧ -a-c-d+e+f < a; omega
    | 50, _, hi => exact False.elim (hi (show 50 ∈ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) by decide))
    | 51, _, _ => change -b < b-c-d-e+f ∧ b-c-d-e+f < b; omega
    | 52, _, _ => change -b < -b+c-d-e+f ∧ -b+c-d-e+f < b; omega
    | 53, _, hi => exact False.elim (hi (show 53 ∈ ([41,53,47,34,25,22,10,31,38,50,44,13] : List Nat) by decide))
    | 54, _, _ => change -b < -b-c+d-e+f ∧ -b-c+d-e+f < b; omega
    | 55, _, _ => change -b < -b-c-d+e+f ∧ -b-c-d+e+f < b; omega
    | _ + 56, hn, _ => omega
