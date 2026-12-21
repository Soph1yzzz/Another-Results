import Std

namespace Odd19Triple

private theorem signed_triple_value (x u v w s t r : Int)
    (hx : 0 < x) (hxu : x < u) (huv : u < v) (hvw : v < w)
    (hs : s = -1 ∨ s = 1) (ht : t = -1 ∨ t = 1) (hr : r = -1 ∨ r = 1)
    (he : x = s*u+t*v+r*w) :
    x = u+v-w ∨ x = w-u-v := by
  rcases hs with rfl | rfl <;>
    rcases ht with rfl | rfl <;>
    rcases hr with rfl | rfl <;>
    omega

theorem unique_smaller_signed_triple_value (x y u v w s t r s' t' r' : Int)
    (hx : 0 < x) (hxu : x < u) (hy : 0 < y) (hyu : y < u)
    (huv : u < v) (hvw : v < w)
    (hs : s = -1 ∨ s = 1) (ht : t = -1 ∨ t = 1) (hr : r = -1 ∨ r = 1)
    (hs' : s' = -1 ∨ s' = 1) (ht' : t' = -1 ∨ t' = 1) (hr' : r' = -1 ∨ r' = 1)
    (he : x = s*u+t*v+r*w) (he' : y = s'*u+t'*v+r'*w) :
    x=y := by
  have h1 := signed_triple_value x u v w s t r hx hxu huv hvw hs ht hr he
  have h2 := signed_triple_value y u v w s' t' r' hy hyu huv hvw hs' ht' hr' he'
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

end Odd19Triple
