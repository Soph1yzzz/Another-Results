import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum

theorem FarkasClosedPart0 (b1 b2 b3 b4 b5 b6 : ℤ) (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6) :
  (fun (D P : ℕ → ℤ) => ∀ q : ℕ × ℕ, q ∈ ([(441,405),(435,405),(1162,405),(417,405),(1144,405),(405,407),(405,411),(405,413),(405,423),(405,459),(405,603),(405,597),(405,1324),(405,579),(405,1306),(405,569),(405,573),(405,575),(405,585),(405,621),(405,675),(405,657),(405,651),(405,1378)] : List (ℕ × ℕ)) → ¬ ((-P q.1 < D q.1 ∧ D q.1 < P q.1) ∧ (-P q.2 < D q.2 ∧ D q.2 < P q.2)))
    (fun n => (((n / 1 % 3 : ℕ) : ℤ)-1)*b1 + (((n / 3 % 3 : ℕ) : ℤ)-1)*b2 + (((n / 9 % 3 : ℕ) : ℤ)-1)*b3 + (((n / 27 % 3 : ℕ) : ℤ)-1)*b4 + (((n / 81 % 3 : ℕ) : ℤ)-1)*b5 + (((n / 243 % 3 : ℕ) : ℤ)-1)*b6)
    (fun n => if n / 729 = 0 then b1 else if n / 729 = 1 then b2 else if n / 729 = 2 then b3 else if n / 729 = 3 then b4 else if n / 729 = 4 then b5 else b6) := by
  dsimp only
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst q
  all_goals norm_num
  all_goals omega

theorem FarkasClosedPart1 (b1 b2 b3 b4 b5 b6 : ℤ) (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6) :
  (fun (D P : ℕ → ℤ) => ∀ q : ℕ × ℕ, q ∈ ([(407,413),(407,575),(411,413),(411,575),(603,567),(603,513),(603,495),(603,489),(603,1216),(597,567),(597,513),(597,495),(597,489),(597,1216),(1324,567),(1324,513),(1324,495),(1324,489),(1324,1216),(579,567),(579,513),(579,495),(579,489),(579,1216)] : List (ℕ × ℕ)) → ¬ ((-P q.1 < D q.1 ∧ D q.1 < P q.1) ∧ (-P q.2 < D q.2 ∧ D q.2 < P q.2)))
    (fun n => (((n / 1 % 3 : ℕ) : ℤ)-1)*b1 + (((n / 3 % 3 : ℕ) : ℤ)-1)*b2 + (((n / 9 % 3 : ℕ) : ℤ)-1)*b3 + (((n / 27 % 3 : ℕ) : ℤ)-1)*b4 + (((n / 81 % 3 : ℕ) : ℤ)-1)*b5 + (((n / 243 % 3 : ℕ) : ℤ)-1)*b6)
    (fun n => if n / 729 = 0 then b1 else if n / 729 = 1 then b2 else if n / 729 = 2 then b3 else if n / 729 = 3 then b4 else if n / 729 = 4 then b5 else b6) := by
  dsimp only
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst q
  all_goals norm_num
  all_goals omega

theorem FarkasClosedPart2 (b1 b2 b3 b4 b5 b6 : ℤ) (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6) :
  (fun (D P : ℕ → ℤ) => ∀ q : ℕ × ℕ, q ∈ ([(1306,567),(1306,513),(1306,495),(1306,489),(1306,1216),(2029,489),(2029,1216),(567,569),(567,573),(567,575),(567,585),(567,621),(567,675),(567,657),(567,651),(567,1378),(569,575),(569,513),(569,495),(569,489),(569,1216),(573,575),(573,513),(573,495)] : List (ℕ × ℕ)) → ¬ ((-P q.1 < D q.1 ∧ D q.1 < P q.1) ∧ (-P q.2 < D q.2 ∧ D q.2 < P q.2)))
    (fun n => (((n / 1 % 3 : ℕ) : ℤ)-1)*b1 + (((n / 3 % 3 : ℕ) : ℤ)-1)*b2 + (((n / 9 % 3 : ℕ) : ℤ)-1)*b3 + (((n / 27 % 3 : ℕ) : ℤ)-1)*b4 + (((n / 81 % 3 : ℕ) : ℤ)-1)*b5 + (((n / 243 % 3 : ℕ) : ℤ)-1)*b6)
    (fun n => if n / 729 = 0 then b1 else if n / 729 = 1 then b2 else if n / 729 = 2 then b3 else if n / 729 = 3 then b4 else if n / 729 = 4 then b5 else b6) := by
  dsimp only
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst q
  all_goals norm_num
  all_goals omega

theorem FarkasClosedPart3 (b1 b2 b3 b4 b5 b6 : ℤ) (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6) :
  (fun (D P : ℕ → ℤ) => ∀ q : ℕ × ℕ, q ∈ ([(573,489),(573,1216),(575,513),(575,515),(575,519),(575,495),(575,497),(575,501),(575,489),(575,491),(575,1216),(575,1222),(585,513),(585,495),(585,489),(585,1216),(621,513),(621,495),(621,489),(621,1216),(525,513),(525,495),(525,489),(525,1216)] : List (ℕ × ℕ)) → ¬ ((-P q.1 < D q.1 ∧ D q.1 < P q.1) ∧ (-P q.2 < D q.2 ∧ D q.2 < P q.2)))
    (fun n => (((n / 1 % 3 : ℕ) : ℤ)-1)*b1 + (((n / 3 % 3 : ℕ) : ℤ)-1)*b2 + (((n / 9 % 3 : ℕ) : ℤ)-1)*b3 + (((n / 27 % 3 : ℕ) : ℤ)-1)*b4 + (((n / 81 % 3 : ℕ) : ℤ)-1)*b5 + (((n / 243 % 3 : ℕ) : ℤ)-1)*b6)
    (fun n => if n / 729 = 0 then b1 else if n / 729 = 1 then b2 else if n / 729 = 2 then b3 else if n / 729 = 3 then b4 else if n / 729 = 4 then b5 else b6) := by
  dsimp only
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst q
  all_goals norm_num
  all_goals omega

theorem FarkasClosedPart4 (b1 b2 b3 b4 b5 b6 : ℤ) (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6) :
  (fun (D P : ℕ → ℤ) => ∀ q : ℕ × ℕ, q ∈ ([(1252,513),(1252,495),(1252,489),(1252,1216),(1975,489),(1975,1216),(513,515),(513,519),(513,521),(513,531),(513,675),(513,549),(513,657),(513,543),(513,651),(513,1270),(513,1378),(515,521),(515,495),(515,489),(515,1216),(519,521),(519,495),(519,489)] : List (ℕ × ℕ)) → ¬ ((-P q.1 < D q.1 ∧ D q.1 < P q.1) ∧ (-P q.2 < D q.2 ∧ D q.2 < P q.2)))
    (fun n => (((n / 1 % 3 : ℕ) : ℤ)-1)*b1 + (((n / 3 % 3 : ℕ) : ℤ)-1)*b2 + (((n / 9 % 3 : ℕ) : ℤ)-1)*b3 + (((n / 27 % 3 : ℕ) : ℤ)-1)*b4 + (((n / 81 % 3 : ℕ) : ℤ)-1)*b5 + (((n / 243 % 3 : ℕ) : ℤ)-1)*b6)
    (fun n => if n / 729 = 0 then b1 else if n / 729 = 1 then b2 else if n / 729 = 2 then b3 else if n / 729 = 3 then b4 else if n / 729 = 4 then b5 else b6) := by
  dsimp only
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst q
  all_goals norm_num
  all_goals omega

theorem FarkasClosedPart5 (b1 b2 b3 b4 b5 b6 : ℤ) (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6) :
  (fun (D P : ℕ → ℤ) => ∀ q : ℕ × ℕ, q ∈ ([(519,1216),(521,495),(521,497),(521,501),(521,489),(521,491),(521,1216),(521,1222),(531,495),(531,489),(531,1216),(675,495),(675,489),(675,1216),(495,497),(495,501),(495,503),(495,549),(495,657),(495,507),(495,509),(495,543),(495,651),(495,1234)] : List (ℕ × ℕ)) → ¬ ((-P q.1 < D q.1 ∧ D q.1 < P q.1) ∧ (-P q.2 < D q.2 ∧ D q.2 < P q.2)))
    (fun n => (((n / 1 % 3 : ℕ) : ℤ)-1)*b1 + (((n / 3 % 3 : ℕ) : ℤ)-1)*b2 + (((n / 9 % 3 : ℕ) : ℤ)-1)*b3 + (((n / 27 % 3 : ℕ) : ℤ)-1)*b4 + (((n / 81 % 3 : ℕ) : ℤ)-1)*b5 + (((n / 243 % 3 : ℕ) : ℤ)-1)*b6)
    (fun n => if n / 729 = 0 then b1 else if n / 729 = 1 then b2 else if n / 729 = 2 then b3 else if n / 729 = 3 then b4 else if n / 729 = 4 then b5 else b6) := by
  dsimp only
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst q
  all_goals norm_num
  all_goals omega

theorem FarkasClosedPart6 (b1 b2 b3 b4 b5 b6 : ℤ) (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6) :
  (fun (D P : ℕ → ℤ) => ∀ q : ℕ × ℕ, q ∈ ([(495,1240),(495,1270),(495,1378),(497,503),(497,489),(497,509),(497,1216),(497,1240),(501,503),(501,489),(501,509),(501,1216),(501,1240),(503,489),(503,491),(503,1216),(503,1222),(549,489),(549,1216),(657,489),(657,1216),(489,491),(489,507),(489,509)] : List (ℕ × ℕ)) → ¬ ((-P q.1 < D q.1 ∧ D q.1 < P q.1) ∧ (-P q.2 < D q.2 ∧ D q.2 < P q.2)))
    (fun n => (((n / 1 % 3 : ℕ) : ℤ)-1)*b1 + (((n / 3 % 3 : ℕ) : ℤ)-1)*b2 + (((n / 9 % 3 : ℕ) : ℤ)-1)*b3 + (((n / 27 % 3 : ℕ) : ℤ)-1)*b4 + (((n / 81 % 3 : ℕ) : ℤ)-1)*b5 + (((n / 243 % 3 : ℕ) : ℤ)-1)*b6)
    (fun n => if n / 729 = 0 then b1 else if n / 729 = 1 then b2 else if n / 729 = 2 then b3 else if n / 729 = 3 then b4 else if n / 729 = 4 then b5 else b6) := by
  dsimp only
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst q
  all_goals norm_num
  all_goals omega

theorem FarkasClosedPart7 (b1 b2 b3 b4 b5 b6 : ℤ) (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6) :
  (fun (D P : ℕ → ℤ) => ∀ q : ℕ × ℕ, q ∈ ([(489,543),(489,651),(489,1222),(489,1234),(489,1240),(489,1270),(489,1378),(491,509),(491,1216),(491,1240),(507,509),(507,1216),(507,1240),(509,1216),(509,1222),(509,1234),(543,1216),(651,1216),(1216,1222),(1216,1234),(1216,1240),(1216,1270),(1216,1378),(1222,1240)] : List (ℕ × ℕ)) → ¬ ((-P q.1 < D q.1 ∧ D q.1 < P q.1) ∧ (-P q.2 < D q.2 ∧ D q.2 < P q.2)))
    (fun n => (((n / 1 % 3 : ℕ) : ℤ)-1)*b1 + (((n / 3 % 3 : ℕ) : ℤ)-1)*b2 + (((n / 9 % 3 : ℕ) : ℤ)-1)*b3 + (((n / 27 % 3 : ℕ) : ℤ)-1)*b4 + (((n / 81 % 3 : ℕ) : ℤ)-1)*b5 + (((n / 243 % 3 : ℕ) : ℤ)-1)*b6)
    (fun n => if n / 729 = 0 then b1 else if n / 729 = 1 then b2 else if n / 729 = 2 then b3 else if n / 729 = 3 then b4 else if n / 729 = 4 then b5 else b6) := by
  dsimp only
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst q
  all_goals norm_num
  all_goals omega

theorem FarkasClosedPart8 (b1 b2 b3 b4 b5 b6 : ℤ) (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6) :
  (fun (D P : ℕ → ℤ) => ∀ q : ℕ × ℕ, q ∈ ([(1234,1240)] : List (ℕ × ℕ)) → ¬ ((-P q.1 < D q.1 ∧ D q.1 < P q.1) ∧ (-P q.2 < D q.2 ∧ D q.2 < P q.2)))
    (fun n => (((n / 1 % 3 : ℕ) : ℤ)-1)*b1 + (((n / 3 % 3 : ℕ) : ℤ)-1)*b2 + (((n / 9 % 3 : ℕ) : ℤ)-1)*b3 + (((n / 27 % 3 : ℕ) : ℤ)-1)*b4 + (((n / 81 % 3 : ℕ) : ℤ)-1)*b5 + (((n / 243 % 3 : ℕ) : ℤ)-1)*b6)
    (fun n => if n / 729 = 0 then b1 else if n / 729 = 1 then b2 else if n / 729 = 2 then b3 else if n / 729 = 3 then b4 else if n / 729 = 4 then b5 else b6) := by
  dsimp only
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  all_goals subst q
  all_goals norm_num
  all_goals omega

theorem FarkasClosedAll (b1 b2 b3 b4 b5 b6 : ℤ) (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6) :
  (fun (D P : ℕ → ℤ) => ∀ q : ℕ × ℕ, q ∈ (([(441,405),(435,405),(1162,405),(417,405),(1144,405),(405,407),(405,411),(405,413),(405,423),(405,459),(405,603),(405,597),(405,1324),(405,579),(405,1306),(405,569),(405,573),(405,575),(405,585),(405,621),(405,675),(405,657),(405,651),(405,1378)] : List (ℕ × ℕ)) ++ ([(407,413),(407,575),(411,413),(411,575),(603,567),(603,513),(603,495),(603,489),(603,1216),(597,567),(597,513),(597,495),(597,489),(597,1216),(1324,567),(1324,513),(1324,495),(1324,489),(1324,1216),(579,567),(579,513),(579,495),(579,489),(579,1216)] : List (ℕ × ℕ)) ++ ([(1306,567),(1306,513),(1306,495),(1306,489),(1306,1216),(2029,489),(2029,1216),(567,569),(567,573),(567,575),(567,585),(567,621),(567,675),(567,657),(567,651),(567,1378),(569,575),(569,513),(569,495),(569,489),(569,1216),(573,575),(573,513),(573,495)] : List (ℕ × ℕ)) ++ ([(573,489),(573,1216),(575,513),(575,515),(575,519),(575,495),(575,497),(575,501),(575,489),(575,491),(575,1216),(575,1222),(585,513),(585,495),(585,489),(585,1216),(621,513),(621,495),(621,489),(621,1216),(525,513),(525,495),(525,489),(525,1216)] : List (ℕ × ℕ)) ++ ([(1252,513),(1252,495),(1252,489),(1252,1216),(1975,489),(1975,1216),(513,515),(513,519),(513,521),(513,531),(513,675),(513,549),(513,657),(513,543),(513,651),(513,1270),(513,1378),(515,521),(515,495),(515,489),(515,1216),(519,521),(519,495),(519,489)] : List (ℕ × ℕ)) ++ ([(519,1216),(521,495),(521,497),(521,501),(521,489),(521,491),(521,1216),(521,1222),(531,495),(531,489),(531,1216),(675,495),(675,489),(675,1216),(495,497),(495,501),(495,503),(495,549),(495,657),(495,507),(495,509),(495,543),(495,651),(495,1234)] : List (ℕ × ℕ)) ++ ([(495,1240),(495,1270),(495,1378),(497,503),(497,489),(497,509),(497,1216),(497,1240),(501,503),(501,489),(501,509),(501,1216),(501,1240),(503,489),(503,491),(503,1216),(503,1222),(549,489),(549,1216),(657,489),(657,1216),(489,491),(489,507),(489,509)] : List (ℕ × ℕ)) ++ ([(489,543),(489,651),(489,1222),(489,1234),(489,1240),(489,1270),(489,1378),(491,509),(491,1216),(491,1240),(507,509),(507,1216),(507,1240),(509,1216),(509,1222),(509,1234),(543,1216),(651,1216),(1216,1222),(1216,1234),(1216,1240),(1216,1270),(1216,1378),(1222,1240)] : List (ℕ × ℕ)) ++ ([(1234,1240)] : List (ℕ × ℕ))) → ¬ ((-P q.1 < D q.1 ∧ D q.1 < P q.1) ∧ (-P q.2 < D q.2 ∧ D q.2 < P q.2)))
    (fun n => (((n / 1 % 3 : ℕ) : ℤ)-1)*b1 + (((n / 3 % 3 : ℕ) : ℤ)-1)*b2 + (((n / 9 % 3 : ℕ) : ℤ)-1)*b3 + (((n / 27 % 3 : ℕ) : ℤ)-1)*b4 + (((n / 81 % 3 : ℕ) : ℤ)-1)*b5 + (((n / 243 % 3 : ℕ) : ℤ)-1)*b6)
    (fun n => if n / 729 = 0 then b1 else if n / 729 = 1 then b2 else if n / 729 = 2 then b3 else if n / 729 = 3 then b4 else if n / 729 = 4 then b5 else b6) := by
  dsimp only
  intro q hq
  simp only [List.mem_append] at hq
  rcases hq with hq | hq
  · rcases hq with hq | hq
    · rcases hq with hq | hq
      · rcases hq with hq | hq
        · rcases hq with hq | hq
          · rcases hq with hq | hq
            · rcases hq with hq | hq
              · rcases hq with hq | hq
                · exact FarkasClosedPart0 b1 b2 b3 b4 b5 b6 h1 h12 h23 h34 h45 h56 q hq
                · exact FarkasClosedPart1 b1 b2 b3 b4 b5 b6 h1 h12 h23 h34 h45 h56 q hq
              · exact FarkasClosedPart2 b1 b2 b3 b4 b5 b6 h1 h12 h23 h34 h45 h56 q hq
            · exact FarkasClosedPart3 b1 b2 b3 b4 b5 b6 h1 h12 h23 h34 h45 h56 q hq
          · exact FarkasClosedPart4 b1 b2 b3 b4 b5 b6 h1 h12 h23 h34 h45 h56 q hq
        · exact FarkasClosedPart5 b1 b2 b3 b4 b5 b6 h1 h12 h23 h34 h45 h56 q hq
      · exact FarkasClosedPart6 b1 b2 b3 b4 b5 b6 h1 h12 h23 h34 h45 h56 q hq
    · exact FarkasClosedPart7 b1 b2 b3 b4 b5 b6 h1 h12 h23 h34 h45 h56 q hq
  · exact FarkasClosedPart8 b1 b2 b3 b4 b5 b6 h1 h12 h23 h34 h45 h56 q hq
