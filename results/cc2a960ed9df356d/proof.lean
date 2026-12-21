import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace Erdos982N8

def OrdinalCrossing (L : Fin 8 → Fin 8 → Nat) : Prop :=
  ∀ i j k l : Fin 8, i < j → j < k → k < l →
    (¬ (L i k ≤ L i l ∧ L j l ≤ L j k)) ∧
    (¬ (L i k ≤ L i j ∧ L l j ≤ L l k)) ∧
    (¬ (L j l ≤ L j i ∧ L k i ≤ L k l)) ∧
    (¬ (L l j ≤ L l i ∧ L k i ≤ L k j))

private theorem bound_compare {x y a b : Nat} (hx : x ≤ a) (hy : b ≤ y) (h : a ≤ b) : x ≤ y := by omega
private theorem bound_forward {a b c d : Nat} (h : ¬ (a ≤ b ∧ d ≤ c)) (ha : a ≤ b) : c < d := by omega
private theorem bound_reverse {a b c d : Nat} (h : ¬ (a ≤ b ∧ d ≤ c)) (hd : d ≤ c) : b < a := by omega
private theorem bound_lower {x y a : Nat} (h : a ≤ x) (hlt : x < y) : a + 1 ≤ y := by omega
private theorem bound_upper {x y a : Nat} (h : y ≤ a) (hlt : x < y) : x ≤ a - 1 := by omega
private theorem bound_from_not_le {x a : Nat} (h : ¬ x ≤ a) : a + 1 ≤ x := by omega
private theorem bound_contradiction {x a b : Nat} (hl : a ≤ x) (hu : x ≤ b) (h : b < a) : False := by omega

private theorem leaf_0 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : L 0 4 ≤ 1)
    (b1 : L 1 6 ≤ 2)
    : False := by
  have f10 : 1 ≤ L 0 6 := (hbounds 0 6 (by decide)).1
  have f12 : 1 ≤ L 0 7 := (hbounds 0 7 (by decide)).1
  have f14 : 1 ≤ L 1 0 := (hbounds 1 0 (by decide)).1
  have f20 : 1 ≤ L 1 4 := (hbounds 1 4 (by decide)).1
  have f34 : 1 ≤ L 2 4 := (hbounds 2 4 (by decide)).1
  have f37 : L 2 5 ≤ 3 := (hbounds 2 5 (by decide)).2
  have f41 : L 2 7 ≤ 3 := (hbounds 2 7 (by decide)).2
  have f48 : 1 ≤ L 3 4 := (hbounds 3 4 (by decide)).1
  have f55 : L 3 7 ≤ 3 := (hbounds 3 7 (by decide)).2
  have f57 : L 4 0 ≤ 3 := (hbounds 4 0 (by decide)).2
  have f64 : 1 ≤ L 4 5 := (hbounds 4 5 (by decide)).1
  have f112 : L 0 4 ≤ 1 := b0
  have f128 : L 0 4 ≤ L 0 7 := bound_compare f112 f12 (by decide)
  have f129 : L 1 4 < L 1 7 := bound_forward (hO 0 1 4 7 (by decide) (by decide) (by decide)).1 f128
  have f130 : 2 ≤ L 1 7 := bound_lower f20 f129
  have f142 : L 0 4 ≤ L 0 6 := bound_compare f112 f10 (by decide)
  have f143 : L 2 4 < L 2 6 := bound_forward (hO 0 2 4 6 (by decide) (by decide) (by decide)).1 f142
  have f144 : 2 ≤ L 2 6 := bound_lower f34 f143
  have f161 : L 0 4 ≤ L 0 6 := bound_compare f112 f10 (by decide)
  have f162 : L 3 4 < L 3 6 := bound_forward (hO 0 3 4 6 (by decide) (by decide) (by decide)).1 f161
  have f163 : 2 ≤ L 3 6 := bound_lower f48 f162
  have f173 : L 1 6 ≤ 2 := b1
  have f174 : L 0 4 ≤ L 0 6 := bound_compare f112 f10 (by decide)
  have f175 : L 1 4 < L 1 6 := bound_forward (hO 0 1 4 6 (by decide) (by decide) (by decide)).1 f174
  have f176 : L 1 4 ≤ 1 := bound_upper f173 f175
  have f185 : L 1 6 ≤ L 1 7 := bound_compare f173 f130 (by decide)
  have f186 : L 2 6 < L 2 7 := bound_forward (hO 1 2 6 7 (by decide) (by decide) (by decide)).1 f185
  have f187 : 3 ≤ L 2 7 := bound_lower f144 f186
  have f188 : L 2 6 ≤ 2 := bound_upper f41 f186
  have f189 : L 1 6 ≤ L 1 7 := bound_compare f173 f130 (by decide)
  have f190 : L 3 6 < L 3 7 := bound_forward (hO 1 3 6 7 (by decide) (by decide) (by decide)).1 f189
  have f191 : 3 ≤ L 3 7 := bound_lower f163 f190
  have f192 : L 3 6 ≤ 2 := bound_upper f55 f190
  have f207 : L 2 5 ≤ L 2 7 := bound_compare f37 f187 (by decide)
  have f208 : L 3 5 < L 3 7 := bound_forward (hO 2 3 5 7 (by decide) (by decide) (by decide)).1 f207
  have f209 : L 3 5 ≤ 2 := bound_upper f55 f208
  have f213 : L 3 5 ≤ L 3 6 := bound_compare f209 f163 (by decide)
  have f214 : L 4 5 < L 4 6 := bound_forward (hO 3 4 5 6 (by decide) (by decide) (by decide)).1 f213
  have f215 : 2 ≤ L 4 6 := bound_lower f64 f214
  have f217 : L 3 6 ≤ L 3 7 := bound_compare f192 f191 (by decide)
  have f218 : L 4 6 < L 4 7 := bound_forward (hO 3 4 6 7 (by decide) (by decide) (by decide)).1 f217
  have f219 : 3 ≤ L 4 7 := bound_lower f215 f218
  have f223 : L 1 4 ≤ L 1 0 := bound_compare f176 f14 (by decide)
  have f224 : L 2 4 < L 2 0 := bound_forward (hO 0 1 2 4 (by decide) (by decide) (by decide)).2.2.1 f223
  have f225 : 2 ≤ L 2 0 := bound_lower f34 f224
  have f235 : L 2 6 ≤ L 2 0 := bound_compare f188 f225 (by decide)
  have f236 : L 3 6 < L 3 0 := bound_forward (hO 0 2 3 6 (by decide) (by decide) (by decide)).2.2.1 f235
  have f237 : 3 ≤ L 3 0 := bound_lower f163 f236
  have f253 : L 3 7 ≤ L 3 0 := bound_compare f55 f237 (by decide)
  have f254 : L 4 7 < L 4 0 := bound_forward (hO 0 3 4 7 (by decide) (by decide) (by decide)).2.2.1 f253
  have f256 : L 4 7 ≤ 2 := bound_upper f57 f254
  exact bound_contradiction f219 f256 (by decide)

private theorem leaf_1 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : L 0 4 ≤ 1)
    (b1 : ¬ L 1 6 ≤ 2)
    : False := by
  have f8 : 1 ≤ L 0 5 := (hbounds 0 5 (by decide)).1
  have f12 : 1 ≤ L 0 7 := (hbounds 0 7 (by decide)).1
  have f14 : 1 ≤ L 1 0 := (hbounds 1 0 (by decide)).1
  have f23 : L 1 5 ≤ 3 := (hbounds 1 5 (by decide)).2
  have f25 : L 1 6 ≤ 3 := (hbounds 1 6 (by decide)).2
  have f34 : 1 ≤ L 2 4 := (hbounds 2 4 (by decide)).1
  have f39 : L 2 6 ≤ 3 := (hbounds 2 6 (by decide)).2
  have f41 : L 2 7 ≤ 3 := (hbounds 2 7 (by decide)).2
  have f43 : L 3 0 ≤ 3 := (hbounds 3 0 (by decide)).2
  have f48 : 1 ≤ L 3 4 := (hbounds 3 4 (by decide)).1
  have f55 : L 3 7 ≤ 3 := (hbounds 3 7 (by decide)).2
  have f112 : L 0 4 ≤ 1 := b0
  have f135 : L 0 4 ≤ L 0 5 := bound_compare f112 f8 (by decide)
  have f136 : L 2 4 < L 2 5 := bound_forward (hO 0 2 4 5 (by decide) (by decide) (by decide)).1 f135
  have f137 : 2 ≤ L 2 5 := bound_lower f34 f136
  have f148 : L 0 4 ≤ L 0 7 := bound_compare f112 f12 (by decide)
  have f149 : L 2 4 < L 2 7 := bound_forward (hO 0 2 4 7 (by decide) (by decide) (by decide)).1 f148
  have f150 : 2 ≤ L 2 7 := bound_lower f34 f149
  have f154 : L 0 4 ≤ L 0 5 := bound_compare f112 f8 (by decide)
  have f155 : L 3 4 < L 3 5 := bound_forward (hO 0 3 4 5 (by decide) (by decide) (by decide)).1 f154
  have f156 : 2 ≤ L 3 5 := bound_lower f48 f155
  have f173 : 3 ≤ L 1 6 := bound_from_not_le b1
  have f181 : L 1 5 ≤ L 1 6 := bound_compare f23 f173 (by decide)
  have f182 : L 2 5 < L 2 6 := bound_forward (hO 1 2 5 6 (by decide) (by decide) (by decide)).1 f181
  have f183 : 3 ≤ L 2 6 := bound_lower f137 f182
  have f184 : L 2 5 ≤ 2 := bound_upper f39 f182
  have f185 : L 2 7 ≤ L 2 6 := bound_compare f41 f183 (by decide)
  have f186 : L 1 7 < L 1 6 := bound_reverse (hO 1 2 6 7 (by decide) (by decide) (by decide)).1 f185
  have f187 : L 1 7 ≤ 2 := bound_upper f25 f186
  have f188 : L 1 5 ≤ L 1 6 := bound_compare f23 f173 (by decide)
  have f189 : L 3 5 < L 3 6 := bound_forward (hO 1 3 5 6 (by decide) (by decide) (by decide)).1 f188
  have f190 : 3 ≤ L 3 6 := bound_lower f156 f189
  have f199 : L 2 5 ≤ L 2 7 := bound_compare f184 f150 (by decide)
  have f200 : L 3 5 < L 3 7 := bound_forward (hO 2 3 5 7 (by decide) (by decide) (by decide)).1 f199
  have f201 : 3 ≤ L 3 7 := bound_lower f156 f200
  have f202 : L 3 7 ≤ L 3 6 := bound_compare f55 f190 (by decide)
  have f203 : L 2 7 < L 2 6 := bound_reverse (hO 2 3 6 7 (by decide) (by decide) (by decide)).1 f202
  have f204 : L 2 7 ≤ 2 := bound_upper f39 f203
  have f222 : L 0 4 ≤ L 0 7 := bound_compare f112 f12 (by decide)
  have f223 : L 1 4 < L 1 7 := bound_forward (hO 0 1 4 7 (by decide) (by decide) (by decide)).1 f222
  have f224 : L 1 4 ≤ 1 := bound_upper f187 f223
  have f231 : L 3 0 ≤ L 3 7 := bound_compare f43 f201 (by decide)
  have f232 : L 2 0 < L 2 7 := bound_reverse (hO 0 2 3 7 (by decide) (by decide) (by decide)).2.2.1 f231
  have f233 : L 2 0 ≤ 1 := bound_upper f204 f232
  have f277 : L 1 4 ≤ L 1 0 := bound_compare f224 f14 (by decide)
  have f278 : L 2 4 < L 2 0 := bound_forward (hO 0 1 2 4 (by decide) (by decide) (by decide)).2.2.1 f277
  have f280 : L 2 4 ≤ 0 := bound_upper f233 f278
  exact bound_contradiction f34 f280 (by decide)

private theorem leaf_2 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : L 1 4 ≤ 1)
    : False := by
  have f3 : L 0 2 ≤ 3 := (hbounds 0 2 (by decide)).2
  have f5 : L 0 3 ≤ 3 := (hbounds 0 3 (by decide)).2
  have f9 : L 0 5 ≤ 3 := (hbounds 0 5 (by decide)).2
  have f11 : L 0 6 ≤ 3 := (hbounds 0 6 (by decide)).2
  have f16 : 1 ≤ L 1 2 := (hbounds 1 2 (by decide)).1
  have f18 : 1 ≤ L 1 3 := (hbounds 1 3 (by decide)).1
  have f89 : L 6 2 ≤ 3 := (hbounds 6 2 (by decide)).2
  have f94 : 1 ≤ L 6 5 := (hbounds 6 5 (by decide)).1
  have f103 : L 7 2 ≤ 3 := (hbounds 7 2 (by decide)).2
  have f110 : 1 ≤ L 7 6 := (hbounds 7 6 (by decide)).1
  have f112 : 2 ≤ L 0 4 := bound_from_not_le b0
  have f115 : L 1 4 ≤ 1 := b3
  have f116 : L 1 4 ≤ L 1 2 := bound_compare f115 f16 (by decide)
  have f117 : L 0 4 < L 0 2 := bound_reverse (hO 0 1 2 4 (by decide) (by decide) (by decide)).1 f116
  have f118 : 3 ≤ L 0 2 := bound_lower f112 f117
  have f119 : L 0 4 ≤ 2 := bound_upper f3 f117
  have f124 : L 1 4 ≤ L 1 3 := bound_compare f115 f18 (by decide)
  have f125 : L 0 4 < L 0 3 := bound_reverse (hO 0 1 3 4 (by decide) (by decide) (by decide)).1 f124
  have f126 : 3 ≤ L 0 3 := bound_lower f112 f125
  have f139 : L 0 3 ≤ L 0 2 := bound_compare f5 f118 (by decide)
  have f140 : L 6 3 < L 6 2 := bound_forward (hO 0 2 3 6 (by decide) (by decide) (by decide)).2.1 f139
  have f142 : L 6 3 ≤ 2 := bound_upper f89 f140
  have f143 : L 0 3 ≤ L 0 2 := bound_compare f5 f118 (by decide)
  have f144 : L 7 3 < L 7 2 := bound_forward (hO 0 2 3 7 (by decide) (by decide) (by decide)).2.1 f143
  have f146 : L 7 3 ≤ 2 := bound_upper f103 f144
  have f169 : L 0 4 ≤ L 0 3 := bound_compare f119 f126 (by decide)
  have f170 : L 6 4 < L 6 3 := bound_forward (hO 0 3 4 6 (by decide) (by decide) (by decide)).2.1 f169
  have f172 : L 6 4 ≤ 1 := bound_upper f142 f170
  have f180 : L 0 5 ≤ L 0 3 := bound_compare f9 f126 (by decide)
  have f181 : L 7 5 < L 7 3 := bound_forward (hO 0 3 5 7 (by decide) (by decide) (by decide)).2.1 f180
  have f182 : L 7 5 ≤ 1 := bound_upper f146 f181
  have f186 : L 6 4 ≤ L 6 5 := bound_compare f172 f94 (by decide)
  have f187 : L 0 4 < L 0 5 := bound_reverse (hO 0 4 5 6 (by decide) (by decide) (by decide)).2.1 f186
  have f188 : 3 ≤ L 0 5 := bound_lower f112 f187
  have f198 : L 0 6 ≤ L 0 5 := bound_compare f11 f188 (by decide)
  have f199 : L 7 6 < L 7 5 := bound_forward (hO 0 5 6 7 (by decide) (by decide) (by decide)).2.1 f198
  have f201 : L 7 6 ≤ 0 := bound_upper f182 f199
  exact bound_contradiction f110 f201 (by decide)

private theorem leaf_3 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : L 6 4 ≤ 1)
    : False := by
  have f9 : L 0 5 ≤ 3 := (hbounds 0 5 (by decide)).2
  have f10 : 1 ≤ L 0 6 := (hbounds 0 6 (by decide)).1
  have f12 : 1 ≤ L 0 7 := (hbounds 0 7 (by decide)).1
  have f16 : 1 ≤ L 1 2 := (hbounds 1 2 (by decide)).1
  have f18 : 1 ≤ L 1 3 := (hbounds 1 3 (by decide)).1
  have f23 : L 1 5 ≤ 3 := (hbounds 1 5 (by decide)).2
  have f25 : L 1 6 ≤ 3 := (hbounds 1 6 (by decide)).2
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f39 : L 2 6 ≤ 3 := (hbounds 2 6 (by decide)).2
  have f41 : L 2 7 ≤ 3 := (hbounds 2 7 (by decide)).2
  have f94 : 1 ≤ L 6 5 := (hbounds 6 5 (by decide)).1
  have f103 : L 7 2 ≤ 3 := (hbounds 7 2 (by decide)).2
  have f105 : L 7 3 ≤ 3 := (hbounds 7 3 (by decide)).2
  have f110 : 1 ≤ L 7 6 := (hbounds 7 6 (by decide)).1
  have f112 : 2 ≤ L 0 4 := bound_from_not_le b0
  have f114 : L 1 3 ≤ 2 := b2
  have f115 : 2 ≤ L 1 4 := bound_from_not_le b3
  have f116 : L 1 3 ≤ L 1 4 := bound_compare f114 f115 (by decide)
  have f117 : L 2 3 < L 2 4 := bound_forward (hO 1 2 3 4 (by decide) (by decide) (by decide)).1 f116
  have f118 : 2 ≤ L 2 4 := bound_lower f32 f117
  have f121 : L 6 4 ≤ 1 := b5
  have f122 : L 6 4 ≤ L 6 5 := bound_compare f121 f94 (by decide)
  have f123 : L 0 4 < L 0 5 := bound_reverse (hO 0 4 5 6 (by decide) (by decide) (by decide)).2.1 f122
  have f125 : L 0 4 ≤ 2 := bound_upper f9 f123
  have f134 : L 6 4 ≤ L 6 5 := bound_compare f121 f94 (by decide)
  have f135 : L 1 4 < L 1 5 := bound_reverse (hO 1 4 5 6 (by decide) (by decide) (by decide)).2.1 f134
  have f136 : 3 ≤ L 1 5 := bound_lower f115 f135
  have f141 : L 6 4 ≤ L 6 5 := bound_compare f121 f94 (by decide)
  have f142 : L 2 4 < L 2 5 := bound_reverse (hO 2 4 5 6 (by decide) (by decide) (by decide)).2.1 f141
  have f143 : 3 ≤ L 2 5 := bound_lower f118 f142
  have f164 : L 1 6 ≤ L 1 5 := bound_compare f25 f136 (by decide)
  have f165 : L 0 6 < L 0 5 := bound_reverse (hO 0 1 5 6 (by decide) (by decide) (by decide)).1 f164
  have f166 : L 0 6 ≤ 2 := bound_upper f9 f165
  have f167 : L 0 6 ≤ L 0 4 := bound_compare f166 f112 (by decide)
  have f168 : L 7 6 < L 7 4 := bound_forward (hO 0 4 6 7 (by decide) (by decide) (by decide)).2.1 f167
  have f169 : 2 ≤ L 7 4 := bound_lower f110 f168
  have f174 : L 2 6 ≤ L 2 5 := bound_compare f39 f143 (by decide)
  have f175 : L 1 6 < L 1 5 := bound_reverse (hO 1 2 5 6 (by decide) (by decide) (by decide)).1 f174
  have f176 : L 1 6 ≤ 2 := bound_upper f23 f175
  have f177 : L 2 7 ≤ L 2 5 := bound_compare f41 f143 (by decide)
  have f178 : L 1 7 < L 1 5 := bound_reverse (hO 1 2 5 7 (by decide) (by decide) (by decide)).1 f177
  have f179 : L 1 7 ≤ 2 := bound_upper f23 f178
  have f180 : L 6 4 ≤ L 6 5 := bound_compare f121 f94 (by decide)
  have f181 : L 7 4 < L 7 5 := bound_reverse (hO 4 5 6 7 (by decide) (by decide) (by decide)).2.2.2 f180
  have f182 : 3 ≤ L 7 5 := bound_lower f169 f181
  have f183 : L 1 6 ≤ L 1 4 := bound_compare f176 f115 (by decide)
  have f184 : L 0 6 < L 0 4 := bound_reverse (hO 0 1 4 6 (by decide) (by decide) (by decide)).1 f183
  have f185 : L 0 6 ≤ 1 := bound_upper f125 f184
  have f192 : L 0 6 ≤ L 0 7 := bound_compare f185 f12 (by decide)
  have f193 : L 1 6 < L 1 7 := bound_forward (hO 0 1 6 7 (by decide) (by decide) (by decide)).1 f192
  have f195 : L 1 6 ≤ 1 := bound_upper f179 f193
  have f209 : L 7 3 ≤ L 7 5 := bound_compare f105 f182 (by decide)
  have f210 : L 0 3 < L 0 5 := bound_reverse (hO 0 3 5 7 (by decide) (by decide) (by decide)).2.1 f209
  have f211 : L 0 3 ≤ 2 := bound_upper f9 f210
  have f251 : L 1 6 ≤ L 1 2 := bound_compare f195 f16 (by decide)
  have f252 : L 0 6 < L 0 2 := bound_reverse (hO 0 1 2 6 (by decide) (by decide) (by decide)).1 f251
  have f253 : 2 ≤ L 0 2 := bound_lower f10 f252
  have f263 : L 1 6 ≤ L 1 3 := bound_compare f195 f18 (by decide)
  have f264 : L 0 6 < L 0 3 := bound_reverse (hO 0 1 3 6 (by decide) (by decide) (by decide)).1 f263
  have f265 : 2 ≤ L 0 3 := bound_lower f10 f264
  have f284 : L 0 3 ≤ L 0 2 := bound_compare f211 f253 (by decide)
  have f285 : L 7 3 < L 7 2 := bound_forward (hO 0 2 3 7 (by decide) (by decide) (by decide)).2.1 f284
  have f287 : L 7 3 ≤ 2 := bound_upper f103 f285
  have f300 : L 0 4 ≤ L 0 3 := bound_compare f125 f265 (by decide)
  have f301 : L 7 4 < L 7 3 := bound_forward (hO 0 3 4 7 (by decide) (by decide) (by decide)).2.1 f300
  have f303 : L 7 4 ≤ 1 := bound_upper f287 f301
  exact bound_contradiction f169 f303 (by decide)

private theorem leaf_4 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : L 7 4 ≤ 1)
    : False := by
  have f9 : L 0 5 ≤ 3 := (hbounds 0 5 (by decide)).2
  have f11 : L 0 6 ≤ 3 := (hbounds 0 6 (by decide)).2
  have f25 : L 1 6 ≤ 3 := (hbounds 1 6 (by decide)).2
  have f108 : 1 ≤ L 7 5 := (hbounds 7 5 (by decide)).1
  have f110 : 1 ≤ L 7 6 := (hbounds 7 6 (by decide)).1
  have f112 : 2 ≤ L 0 4 := bound_from_not_le b0
  have f115 : 2 ≤ L 1 4 := bound_from_not_le b3
  have f124 : L 7 4 ≤ 1 := b8
  have f125 : L 7 4 ≤ L 7 5 := bound_compare f124 f108 (by decide)
  have f126 : L 0 4 < L 0 5 := bound_reverse (hO 0 4 5 7 (by decide) (by decide) (by decide)).2.1 f125
  have f127 : 3 ≤ L 0 5 := bound_lower f112 f126
  have f133 : L 7 4 ≤ L 7 6 := bound_compare f124 f110 (by decide)
  have f134 : L 0 4 < L 0 6 := bound_reverse (hO 0 4 6 7 (by decide) (by decide) (by decide)).2.1 f133
  have f135 : 3 ≤ L 0 6 := bound_lower f112 f134
  have f140 : L 0 6 ≤ L 0 5 := bound_compare f11 f127 (by decide)
  have f141 : L 7 6 < L 7 5 := bound_forward (hO 0 5 6 7 (by decide) (by decide) (by decide)).2.1 f140
  have f142 : 2 ≤ L 7 5 := bound_lower f110 f141
  have f144 : L 7 4 ≤ L 7 5 := bound_compare f124 f142 (by decide)
  have f145 : L 1 4 < L 1 5 := bound_reverse (hO 1 4 5 7 (by decide) (by decide) (by decide)).2.1 f144
  have f146 : 3 ≤ L 1 5 := bound_lower f115 f145
  have f204 : L 0 5 ≤ L 0 6 := bound_compare f9 f135 (by decide)
  have f205 : L 1 5 < L 1 6 := bound_forward (hO 0 1 5 6 (by decide) (by decide) (by decide)).1 f204
  have f207 : L 1 5 ≤ 2 := bound_upper f25 f205
  exact bound_contradiction f146 f207 (by decide)

private theorem leaf_5 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : L 7 6 ≤ 2)
    (b11 : L 0 2 ≤ 2)
    (b12 : L 0 6 ≤ 2)
    (b13 : L 2 6 ≤ 1)
    (b14 : L 0 3 ≤ 2)
    : False := by
  have f7 : L 0 4 ≤ 3 := (hbounds 0 4 (by decide)).2
  have f10 : 1 ≤ L 0 6 := (hbounds 0 6 (by decide)).1
  have f16 : 1 ≤ L 1 2 := (hbounds 1 2 (by decide)).1
  have f23 : L 1 5 ≤ 3 := (hbounds 1 5 (by decide)).2
  have f24 : 1 ≤ L 1 6 := (hbounds 1 6 (by decide)).1
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f36 : 1 ≤ L 2 5 := (hbounds 2 5 (by decide)).1
  have f103 : L 7 2 ≤ 3 := (hbounds 7 2 (by decide)).2
  have f110 : 1 ≤ L 7 6 := (hbounds 7 6 (by decide)).1
  have f112 : 2 ≤ L 0 4 := bound_from_not_le b0
  have f114 : L 1 3 ≤ 2 := b2
  have f128 : L 0 6 ≤ 2 := b12
  have f129 : L 2 6 ≤ 1 := b13
  have f130 : L 2 6 ≤ L 2 3 := bound_compare f129 f32 (by decide)
  have f131 : L 0 6 < L 0 3 := bound_reverse (hO 0 2 3 6 (by decide) (by decide) (by decide)).1 f130
  have f132 : 2 ≤ L 0 3 := bound_lower f10 f131
  have f141 : L 2 6 ≤ L 2 5 := bound_compare f129 f36 (by decide)
  have f142 : L 0 6 < L 0 5 := bound_reverse (hO 0 2 5 6 (by decide) (by decide) (by decide)).1 f141
  have f143 : 2 ≤ L 0 5 := bound_lower f10 f142
  have f151 : L 0 6 ≤ L 0 5 := bound_compare f128 f143 (by decide)
  have f152 : L 7 6 < L 7 5 := bound_forward (hO 0 5 6 7 (by decide) (by decide) (by decide)).2.1 f151
  have f153 : 2 ≤ L 7 5 := bound_lower f110 f152
  have f155 : L 2 6 ≤ L 2 3 := bound_compare f129 f32 (by decide)
  have f156 : L 1 6 < L 1 3 := bound_reverse (hO 1 2 3 6 (by decide) (by decide) (by decide)).1 f155
  have f157 : 2 ≤ L 1 3 := bound_lower f24 f156
  have f158 : L 1 6 ≤ 1 := bound_upper f114 f156
  have f195 : L 1 6 ≤ L 1 2 := bound_compare f158 f16 (by decide)
  have f196 : L 0 6 < L 0 2 := bound_reverse (hO 0 1 2 6 (by decide) (by decide) (by decide)).1 f195
  have f197 : 2 ≤ L 0 2 := bound_lower f10 f196
  have f214 : L 0 3 ≤ 2 := b14
  have f215 : L 0 3 ≤ L 0 4 := bound_compare f214 f112 (by decide)
  have f216 : L 1 3 < L 1 4 := bound_forward (hO 0 1 3 4 (by decide) (by decide) (by decide)).1 f215
  have f217 : 3 ≤ L 1 4 := bound_lower f157 f216
  have f221 : L 1 5 ≤ L 1 4 := bound_compare f23 f217 (by decide)
  have f222 : L 0 5 < L 0 4 := bound_reverse (hO 0 1 4 5 (by decide) (by decide) (by decide)).1 f221
  have f224 : L 0 5 ≤ 2 := bound_upper f7 f222
  have f240 : L 0 3 ≤ L 0 2 := bound_compare f214 f197 (by decide)
  have f241 : L 7 3 < L 7 2 := bound_forward (hO 0 2 3 7 (by decide) (by decide) (by decide)).2.1 f240
  have f243 : L 7 3 ≤ 2 := bound_upper f103 f241
  have f250 : L 0 5 ≤ L 0 3 := bound_compare f224 f132 (by decide)
  have f251 : L 7 5 < L 7 3 := bound_forward (hO 0 3 5 7 (by decide) (by decide) (by decide)).2.1 f250
  have f253 : L 7 5 ≤ 1 := bound_upper f243 f251
  exact bound_contradiction f153 f253 (by decide)

private theorem leaf_6 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : L 7 6 ≤ 2)
    (b11 : L 0 2 ≤ 2)
    (b12 : L 0 6 ≤ 2)
    (b13 : L 2 6 ≤ 1)
    (b14 : ¬ L 0 3 ≤ 2)
    : False := by
  have f7 : L 0 4 ≤ 3 := (hbounds 0 4 (by decide)).2
  have f9 : L 0 5 ≤ 3 := (hbounds 0 5 (by decide)).2
  have f10 : 1 ≤ L 0 6 := (hbounds 0 6 (by decide)).1
  have f16 : 1 ≤ L 1 2 := (hbounds 1 2 (by decide)).1
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f36 : 1 ≤ L 2 5 := (hbounds 2 5 (by decide)).1
  have f89 : L 6 2 ≤ 3 := (hbounds 6 2 (by decide)).2
  have f105 : L 7 3 ≤ 3 := (hbounds 7 3 (by decide)).2
  have f110 : 1 ≤ L 7 6 := (hbounds 7 6 (by decide)).1
  have f114 : L 1 3 ≤ 2 := b2
  have f121 : 2 ≤ L 6 4 := bound_from_not_le b5
  have f124 : 2 ≤ L 7 4 := bound_from_not_le b8
  have f128 : L 0 6 ≤ 2 := b12
  have f129 : L 2 6 ≤ 1 := b13
  have f141 : L 2 6 ≤ L 2 5 := bound_compare f129 f36 (by decide)
  have f142 : L 0 6 < L 0 5 := bound_reverse (hO 0 2 5 6 (by decide) (by decide) (by decide)).1 f141
  have f143 : 2 ≤ L 0 5 := bound_lower f10 f142
  have f151 : L 0 6 ≤ L 0 5 := bound_compare f128 f143 (by decide)
  have f152 : L 7 6 < L 7 5 := bound_forward (hO 0 5 6 7 (by decide) (by decide) (by decide)).2.1 f151
  have f153 : 2 ≤ L 7 5 := bound_lower f110 f152
  have f155 : L 2 6 ≤ L 2 3 := bound_compare f129 f32 (by decide)
  have f156 : L 1 6 < L 1 3 := bound_reverse (hO 1 2 3 6 (by decide) (by decide) (by decide)).1 f155
  have f158 : L 1 6 ≤ 1 := bound_upper f114 f156
  have f195 : L 1 6 ≤ L 1 2 := bound_compare f158 f16 (by decide)
  have f196 : L 0 6 < L 0 2 := bound_reverse (hO 0 1 2 6 (by decide) (by decide) (by decide)).1 f195
  have f197 : 2 ≤ L 0 2 := bound_lower f10 f196
  have f214 : 3 ≤ L 0 3 := bound_from_not_le b14
  have f219 : L 0 4 ≤ L 0 3 := bound_compare f7 f214 (by decide)
  have f220 : L 6 4 < L 6 3 := bound_forward (hO 0 3 4 6 (by decide) (by decide) (by decide)).2.1 f219
  have f221 : 3 ≤ L 6 3 := bound_lower f121 f220
  have f223 : L 0 4 ≤ L 0 3 := bound_compare f7 f214 (by decide)
  have f224 : L 7 4 < L 7 3 := bound_forward (hO 0 3 4 7 (by decide) (by decide) (by decide)).2.1 f223
  have f226 : L 7 4 ≤ 2 := bound_upper f105 f224
  have f230 : L 7 4 ≤ L 7 5 := bound_compare f226 f153 (by decide)
  have f231 : L 0 4 < L 0 5 := bound_reverse (hO 0 4 5 7 (by decide) (by decide) (by decide)).2.1 f230
  have f233 : L 0 4 ≤ 2 := bound_upper f9 f231
  have f244 : L 6 2 ≤ L 6 3 := bound_compare f89 f221 (by decide)
  have f245 : L 7 2 < L 7 3 := bound_reverse (hO 2 3 6 7 (by decide) (by decide) (by decide)).2.2.2 f244
  have f246 : L 7 2 ≤ 2 := bound_upper f105 f245
  have f273 : L 0 4 ≤ L 0 2 := bound_compare f233 f197 (by decide)
  have f274 : L 7 4 < L 7 2 := bound_forward (hO 0 2 4 7 (by decide) (by decide) (by decide)).2.1 f273
  have f276 : L 7 4 ≤ 1 := bound_upper f246 f274
  exact bound_contradiction f124 f276 (by decide)

private theorem leaf_7 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : L 7 6 ≤ 2)
    (b11 : L 0 2 ≤ 2)
    (b12 : L 0 6 ≤ 2)
    (b13 : ¬ L 2 6 ≤ 1)
    (b14 : L 1 0 ≤ 2)
    (b15 : L 1 6 ≤ 1)
    : False := by
  have f12 : 1 ≤ L 0 7 := (hbounds 0 7 (by decide)).1
  have f14 : 1 ≤ L 1 0 := (hbounds 1 0 (by decide)).1
  have f16 : 1 ≤ L 1 2 := (hbounds 1 2 (by decide)).1
  have f37 : L 2 5 ≤ 3 := (hbounds 2 5 (by decide)).2
  have f41 : L 2 7 ≤ 3 := (hbounds 2 7 (by decide)).2
  have f43 : L 3 0 ≤ 3 := (hbounds 3 0 (by decide)).2
  have f52 : 1 ≤ L 3 6 := (hbounds 3 6 (by decide)).1
  have f57 : L 4 0 ≤ 3 := (hbounds 4 0 (by decide)).2
  have f64 : 1 ≤ L 4 5 := (hbounds 4 5 (by decide)).1
  have f127 : L 0 2 ≤ 2 := b11
  have f129 : 2 ≤ L 2 6 := bound_from_not_le b13
  have f131 : L 1 6 ≤ 1 := b15
  have f132 : L 1 6 ≤ L 1 2 := bound_compare f131 f16 (by decide)
  have f133 : L 0 6 < L 0 2 := bound_reverse (hO 0 1 2 6 (by decide) (by decide) (by decide)).1 f132
  have f135 : L 0 6 ≤ 1 := bound_upper f127 f133
  have f136 : L 1 6 ≤ L 1 0 := bound_compare f131 f14 (by decide)
  have f137 : L 2 6 < L 2 0 := bound_forward (hO 0 1 2 6 (by decide) (by decide) (by decide)).2.2.1 f136
  have f138 : 3 ≤ L 2 0 := bound_lower f129 f137
  have f170 : L 2 7 ≤ L 2 0 := bound_compare f41 f138 (by decide)
  have f171 : L 3 7 < L 3 0 := bound_forward (hO 0 2 3 7 (by decide) (by decide) (by decide)).2.2.1 f170
  have f172 : L 3 7 ≤ 2 := bound_upper f43 f171
  have f176 : L 2 7 ≤ L 2 0 := bound_compare f41 f138 (by decide)
  have f177 : L 4 7 < L 4 0 := bound_forward (hO 0 2 4 7 (by decide) (by decide) (by decide)).2.2.1 f176
  have f178 : L 4 7 ≤ 2 := bound_upper f57 f177
  have f182 : L 0 6 ≤ L 0 7 := bound_compare f135 f12 (by decide)
  have f183 : L 2 6 < L 2 7 := bound_forward (hO 0 2 6 7 (by decide) (by decide) (by decide)).1 f182
  have f184 : 3 ≤ L 2 7 := bound_lower f129 f183
  have f199 : L 0 6 ≤ L 0 7 := bound_compare f135 f12 (by decide)
  have f200 : L 4 6 < L 4 7 := bound_forward (hO 0 4 6 7 (by decide) (by decide) (by decide)).1 f199
  have f202 : L 4 6 ≤ 1 := bound_upper f178 f200
  have f241 : L 2 5 ≤ L 2 7 := bound_compare f37 f184 (by decide)
  have f242 : L 3 5 < L 3 7 := bound_forward (hO 2 3 5 7 (by decide) (by decide) (by decide)).1 f241
  have f243 : L 3 5 ≤ 1 := bound_upper f172 f242
  have f256 : L 3 5 ≤ L 3 6 := bound_compare f243 f52 (by decide)
  have f257 : L 4 5 < L 4 6 := bound_forward (hO 3 4 5 6 (by decide) (by decide) (by decide)).1 f256
  have f259 : L 4 5 ≤ 0 := bound_upper f202 f257
  exact bound_contradiction f64 f259 (by decide)

private theorem leaf_8 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : L 7 6 ≤ 2)
    (b11 : L 0 2 ≤ 2)
    (b12 : L 0 6 ≤ 2)
    (b13 : ¬ L 2 6 ≤ 1)
    (b14 : L 1 0 ≤ 2)
    (b15 : ¬ L 1 6 ≤ 1)
    (b16 : L 0 5 ≤ 2)
    (b17 : L 0 3 ≤ 2)
    (b18 : L 0 6 ≤ 1)
    : False := by
  have f2 : 1 ≤ L 0 2 := (hbounds 0 2 (by decide)).1
  have f8 : 1 ≤ L 0 5 := (hbounds 0 5 (by decide)).1
  have f12 : 1 ≤ L 0 7 := (hbounds 0 7 (by decide)).1
  have f21 : L 1 4 ≤ 3 := (hbounds 1 4 (by decide)).2
  have f23 : L 1 5 ≤ 3 := (hbounds 1 5 (by decide)).2
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f41 : L 2 7 ≤ 3 := (hbounds 2 7 (by decide)).2
  have f89 : L 6 2 ≤ 3 := (hbounds 6 2 (by decide)).2
  have f105 : L 7 3 ≤ 3 := (hbounds 7 3 (by decide)).2
  have f107 : L 7 4 ≤ 3 := (hbounds 7 4 (by decide)).2
  have f110 : 1 ≤ L 7 6 := (hbounds 7 6 (by decide)).1
  have f114 : L 1 3 ≤ 2 := b2
  have f115 : 2 ≤ L 1 4 := bound_from_not_le b3
  have f116 : L 1 3 ≤ L 1 4 := bound_compare f114 f115 (by decide)
  have f117 : L 2 3 < L 2 4 := bound_forward (hO 1 2 3 4 (by decide) (by decide) (by decide)).1 f116
  have f118 : 2 ≤ L 2 4 := bound_lower f32 f117
  have f121 : 2 ≤ L 6 4 := bound_from_not_le b5
  have f131 : 2 ≤ L 1 6 := bound_from_not_le b15
  have f133 : L 0 3 ≤ 2 := b17
  have f134 : L 0 6 ≤ 1 := b18
  have f135 : L 0 6 ≤ L 0 7 := bound_compare f134 f12 (by decide)
  have f136 : L 1 6 < L 1 7 := bound_forward (hO 0 1 6 7 (by decide) (by decide) (by decide)).1 f135
  have f137 : 3 ≤ L 1 7 := bound_lower f131 f136
  have f142 : L 0 6 ≤ L 0 7 := bound_compare f134 f12 (by decide)
  have f143 : L 2 6 < L 2 7 := bound_forward (hO 0 2 6 7 (by decide) (by decide) (by decide)).1 f142
  have f145 : L 2 6 ≤ 2 := bound_upper f41 f143
  have f164 : L 0 6 ≤ L 0 5 := bound_compare f134 f8 (by decide)
  have f165 : L 7 6 < L 7 5 := bound_forward (hO 0 5 6 7 (by decide) (by decide) (by decide)).2.1 f164
  have f166 : 2 ≤ L 7 5 := bound_lower f110 f165
  have f177 : L 1 5 ≤ L 1 7 := bound_compare f23 f137 (by decide)
  have f178 : L 2 5 < L 2 7 := bound_forward (hO 1 2 5 7 (by decide) (by decide) (by decide)).1 f177
  have f179 : L 2 5 ≤ 2 := bound_upper f41 f178
  have f233 : L 2 5 ≤ L 2 4 := bound_compare f179 f118 (by decide)
  have f234 : L 1 5 < L 1 4 := bound_reverse (hO 1 2 4 5 (by decide) (by decide) (by decide)).1 f233
  have f235 : L 1 5 ≤ 2 := bound_upper f21 f234
  have f236 : L 1 5 ≤ L 1 6 := bound_compare f235 f131 (by decide)
  have f237 : L 2 5 < L 2 6 := bound_forward (hO 1 2 5 6 (by decide) (by decide) (by decide)).1 f236
  have f238 : L 2 5 ≤ 1 := bound_upper f145 f237
  have f254 : L 2 5 ≤ L 2 3 := bound_compare f238 f32 (by decide)
  have f255 : L 7 5 < L 7 3 := bound_forward (hO 2 3 5 7 (by decide) (by decide) (by decide)).2.1 f254
  have f256 : 3 ≤ L 7 3 := bound_lower f166 f255
  have f264 : L 7 4 ≤ L 7 3 := bound_compare f107 f256 (by decide)
  have f265 : L 6 4 < L 6 3 := bound_forward (hO 3 4 6 7 (by decide) (by decide) (by decide)).2.2.2 f264
  have f266 : 3 ≤ L 6 3 := bound_lower f121 f265
  have f278 : L 2 5 ≤ L 2 3 := bound_compare f238 f32 (by decide)
  have f279 : L 0 5 < L 0 3 := bound_reverse (hO 0 2 3 5 (by decide) (by decide) (by decide)).1 f278
  have f280 : L 0 5 ≤ 1 := bound_upper f133 f279
  have f290 : L 0 5 ≤ L 0 2 := bound_compare f280 f2 (by decide)
  have f291 : L 7 5 < L 7 2 := bound_forward (hO 0 2 5 7 (by decide) (by decide) (by decide)).2.1 f290
  have f292 : 3 ≤ L 7 2 := bound_lower f166 f291
  have f342 : L 7 3 ≤ L 7 2 := bound_compare f105 f292 (by decide)
  have f343 : L 6 3 < L 6 2 := bound_forward (hO 2 3 6 7 (by decide) (by decide) (by decide)).2.2.2 f342
  have f345 : L 6 3 ≤ 2 := bound_upper f89 f343
  exact bound_contradiction f266 f345 (by decide)

private theorem leaf_9 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : L 7 6 ≤ 2)
    (b11 : L 0 2 ≤ 2)
    (b12 : L 0 6 ≤ 2)
    (b13 : ¬ L 2 6 ≤ 1)
    (b14 : L 1 0 ≤ 2)
    (b15 : ¬ L 1 6 ≤ 1)
    (b16 : L 0 5 ≤ 2)
    (b17 : L 0 3 ≤ 2)
    (b18 : ¬ L 0 6 ≤ 1)
    (b19 : L 0 3 ≤ 1)
    : False := by
  have f8 : 1 ≤ L 0 5 := (hbounds 0 5 (by decide)).1
  have f12 : 1 ≤ L 0 7 := (hbounds 0 7 (by decide)).1
  have f18 : 1 ≤ L 1 3 := (hbounds 1 3 (by decide)).1
  have f21 : L 1 4 ≤ 3 := (hbounds 1 4 (by decide)).2
  have f25 : L 1 6 ≤ 3 := (hbounds 1 6 (by decide)).2
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f39 : L 2 6 ≤ 3 := (hbounds 2 6 (by decide)).2
  have f48 : 1 ≤ L 3 4 := (hbounds 3 4 (by decide)).1
  have f55 : L 3 7 ≤ 3 := (hbounds 3 7 (by decide)).2
  have f132 : L 0 5 ≤ 2 := b16
  have f134 : 2 ≤ L 0 6 := bound_from_not_le b18
  have f135 : L 0 5 ≤ L 0 6 := bound_compare f132 f134 (by decide)
  have f136 : L 1 5 < L 1 6 := bound_forward (hO 0 1 5 6 (by decide) (by decide) (by decide)).1 f135
  have f137 : L 1 5 ≤ 2 := bound_upper f25 f136
  have f138 : L 0 5 ≤ L 0 6 := bound_compare f132 f134 (by decide)
  have f139 : L 2 5 < L 2 6 := bound_forward (hO 0 2 5 6 (by decide) (by decide) (by decide)).1 f138
  have f140 : L 2 5 ≤ 2 := bound_upper f39 f139
  have f149 : L 0 3 ≤ 1 := b19
  have f154 : L 0 3 ≤ L 0 5 := bound_compare f149 f8 (by decide)
  have f155 : L 1 3 < L 1 5 := bound_forward (hO 0 1 3 5 (by decide) (by decide) (by decide)).1 f154
  have f156 : 2 ≤ L 1 5 := bound_lower f18 f155
  have f166 : L 0 3 ≤ L 0 7 := bound_compare f149 f12 (by decide)
  have f167 : L 1 3 < L 1 7 := bound_forward (hO 0 1 3 7 (by decide) (by decide) (by decide)).1 f166
  have f168 : 2 ≤ L 1 7 := bound_lower f18 f167
  have f173 : L 0 5 ≤ L 0 6 := bound_compare f132 f134 (by decide)
  have f174 : L 1 5 < L 1 6 := bound_forward (hO 0 1 5 6 (by decide) (by decide) (by decide)).1 f173
  have f175 : 3 ≤ L 1 6 := bound_lower f156 f174
  have f182 : L 0 3 ≤ L 0 5 := bound_compare f149 f8 (by decide)
  have f183 : L 2 3 < L 2 5 := bound_forward (hO 0 2 3 5 (by decide) (by decide) (by decide)).1 f182
  have f184 : 2 ≤ L 2 5 := bound_lower f32 f183
  have f198 : L 0 5 ≤ L 0 6 := bound_compare f132 f134 (by decide)
  have f199 : L 2 5 < L 2 6 := bound_forward (hO 0 2 5 6 (by decide) (by decide) (by decide)).1 f198
  have f200 : 3 ≤ L 2 6 := bound_lower f184 f199
  have f204 : L 1 4 ≤ L 1 6 := bound_compare f21 f175 (by decide)
  have f205 : L 2 4 < L 2 6 := bound_forward (hO 1 2 4 6 (by decide) (by decide) (by decide)).1 f204
  have f206 : L 2 4 ≤ 2 := bound_upper f39 f205
  have f207 : L 1 5 ≤ L 1 7 := bound_compare f137 f168 (by decide)
  have f208 : L 2 5 < L 2 7 := bound_forward (hO 1 2 5 7 (by decide) (by decide) (by decide)).1 f207
  have f209 : 3 ≤ L 2 7 := bound_lower f184 f208
  have f222 : L 2 4 ≤ L 2 5 := bound_compare f206 f184 (by decide)
  have f223 : L 3 4 < L 3 5 := bound_forward (hO 2 3 4 5 (by decide) (by decide) (by decide)).1 f222
  have f224 : 2 ≤ L 3 5 := bound_lower f48 f223
  have f226 : L 2 5 ≤ L 2 6 := bound_compare f140 f200 (by decide)
  have f227 : L 3 5 < L 3 6 := bound_forward (hO 2 3 5 6 (by decide) (by decide) (by decide)).1 f226
  have f228 : 3 ≤ L 3 6 := bound_lower f224 f227
  have f232 : L 2 6 ≤ L 2 7 := bound_compare f39 f209 (by decide)
  have f233 : L 3 6 < L 3 7 := bound_forward (hO 2 3 6 7 (by decide) (by decide) (by decide)).1 f232
  have f235 : L 3 6 ≤ 2 := bound_upper f55 f233
  exact bound_contradiction f228 f235 (by decide)

private theorem leaf_10 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : L 7 6 ≤ 2)
    (b11 : L 0 2 ≤ 2)
    (b12 : L 0 6 ≤ 2)
    (b13 : ¬ L 2 6 ≤ 1)
    (b14 : L 1 0 ≤ 2)
    (b15 : ¬ L 1 6 ≤ 1)
    (b16 : L 0 5 ≤ 2)
    (b17 : L 0 3 ≤ 2)
    (b18 : ¬ L 0 6 ≤ 1)
    (b19 : ¬ L 0 3 ≤ 1)
    : False := by
  have f0 : 1 ≤ L 0 1 := (hbounds 0 1 (by decide)).1
  have f8 : 1 ≤ L 0 5 := (hbounds 0 5 (by decide)).1
  have f12 : 1 ≤ L 0 7 := (hbounds 0 7 (by decide)).1
  have f16 : 1 ≤ L 1 2 := (hbounds 1 2 (by decide)).1
  have f21 : L 1 4 ≤ 3 := (hbounds 1 4 (by decide)).2
  have f25 : L 1 6 ≤ 3 := (hbounds 1 6 (by decide)).2
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f41 : L 2 7 ≤ 3 := (hbounds 2 7 (by decide)).2
  have f73 : L 5 1 ≤ 3 := (hbounds 5 1 (by decide)).2
  have f78 : 1 ≤ L 5 4 := (hbounds 5 4 (by decide)).1
  have f89 : L 6 2 ≤ 3 := (hbounds 6 2 (by decide)).2
  have f94 : 1 ≤ L 6 5 := (hbounds 6 5 (by decide)).1
  have f103 : L 7 2 ≤ 3 := (hbounds 7 2 (by decide)).2
  have f107 : L 7 4 ≤ 3 := (hbounds 7 4 (by decide)).2
  have f108 : 1 ≤ L 7 5 := (hbounds 7 5 (by decide)).1
  have f114 : L 1 3 ≤ 2 := b2
  have f115 : 2 ≤ L 1 4 := bound_from_not_le b3
  have f116 : L 1 3 ≤ L 1 4 := bound_compare f114 f115 (by decide)
  have f117 : L 2 3 < L 2 4 := bound_forward (hO 1 2 3 4 (by decide) (by decide) (by decide)).1 f116
  have f118 : 2 ≤ L 2 4 := bound_lower f32 f117
  have f127 : L 0 2 ≤ 2 := b11
  have f132 : L 0 5 ≤ 2 := b16
  have f133 : L 0 3 ≤ 2 := b17
  have f134 : 2 ≤ L 0 6 := bound_from_not_le b18
  have f135 : L 0 5 ≤ L 0 6 := bound_compare f132 f134 (by decide)
  have f136 : L 1 5 < L 1 6 := bound_forward (hO 0 1 5 6 (by decide) (by decide) (by decide)).1 f135
  have f137 : L 1 5 ≤ 2 := bound_upper f25 f136
  have f149 : 2 ≤ L 0 3 := bound_from_not_le b19
  have f150 : L 0 2 ≤ L 0 3 := bound_compare f127 f149 (by decide)
  have f151 : L 1 2 < L 1 3 := bound_forward (hO 0 1 2 3 (by decide) (by decide) (by decide)).1 f150
  have f152 : 2 ≤ L 1 3 := bound_lower f16 f151
  have f157 : L 1 5 ≤ L 1 3 := bound_compare f137 f152 (by decide)
  have f158 : L 0 5 < L 0 3 := bound_reverse (hO 0 1 3 5 (by decide) (by decide) (by decide)).1 f157
  have f159 : L 0 5 ≤ 1 := bound_upper f133 f158
  have f160 : L 0 3 ≤ L 0 6 := bound_compare f133 f134 (by decide)
  have f161 : L 1 3 < L 1 6 := bound_forward (hO 0 1 3 6 (by decide) (by decide) (by decide)).1 f160
  have f162 : 3 ≤ L 1 6 := bound_lower f152 f161
  have f172 : L 0 5 ≤ L 0 1 := bound_compare f159 f0 (by decide)
  have f173 : L 7 5 < L 7 1 := bound_forward (hO 0 1 5 7 (by decide) (by decide) (by decide)).2.1 f172
  have f174 : 2 ≤ L 7 1 := bound_lower f108 f173
  have f187 : L 0 5 ≤ L 0 3 := bound_compare f159 f149 (by decide)
  have f188 : L 6 5 < L 6 3 := bound_forward (hO 0 3 5 6 (by decide) (by decide) (by decide)).2.1 f187
  have f189 : 2 ≤ L 6 3 := bound_lower f94 f188
  have f193 : L 0 5 ≤ L 0 3 := bound_compare f159 f149 (by decide)
  have f194 : L 7 5 < L 7 3 := bound_forward (hO 0 3 5 7 (by decide) (by decide) (by decide)).2.1 f193
  have f195 : 2 ≤ L 7 3 := bound_lower f108 f194
  have f199 : L 1 4 ≤ L 1 6 := bound_compare f21 f162 (by decide)
  have f200 : L 2 4 < L 2 6 := bound_forward (hO 1 2 4 6 (by decide) (by decide) (by decide)).1 f199
  have f201 : 3 ≤ L 2 6 := bound_lower f118 f200
  have f203 : L 2 7 ≤ L 2 6 := bound_compare f41 f201 (by decide)
  have f204 : L 1 7 < L 1 6 := bound_reverse (hO 1 2 6 7 (by decide) (by decide) (by decide)).1 f203
  have f205 : L 1 7 ≤ 2 := bound_upper f25 f204
  have f209 : L 0 5 ≤ L 0 7 := bound_compare f159 f12 (by decide)
  have f210 : L 1 5 < L 1 7 := bound_forward (hO 0 1 5 7 (by decide) (by decide) (by decide)).1 f209
  have f211 : L 1 5 ≤ 1 := bound_upper f205 f210
  have f215 : L 1 5 ≤ L 1 2 := bound_compare f211 f16 (by decide)
  have f216 : L 0 5 < L 0 2 := bound_reverse (hO 0 1 2 5 (by decide) (by decide) (by decide)).1 f215
  have f217 : 2 ≤ L 0 2 := bound_lower f8 f216
  have f239 : L 0 3 ≤ L 0 2 := bound_compare f133 f217 (by decide)
  have f240 : L 7 3 < L 7 2 := bound_forward (hO 0 2 3 7 (by decide) (by decide) (by decide)).2.1 f239
  have f241 : 3 ≤ L 7 2 := bound_lower f195 f240
  have f242 : L 7 3 ≤ 2 := bound_upper f103 f240
  have f267 : L 7 3 ≤ L 7 1 := bound_compare f242 f174 (by decide)
  have f268 : L 6 3 < L 6 1 := bound_forward (hO 1 3 6 7 (by decide) (by decide) (by decide)).2.2.2 f267
  have f269 : 3 ≤ L 6 1 := bound_lower f189 f268
  have f273 : L 7 4 ≤ L 7 2 := bound_compare f107 f241 (by decide)
  have f274 : L 6 4 < L 6 2 := bound_forward (hO 2 4 6 7 (by decide) (by decide) (by decide)).2.2.2 f273
  have f275 : L 6 4 ≤ 2 := bound_upper f89 f274
  have f276 : L 6 4 ≤ L 6 3 := bound_compare f275 f189 (by decide)
  have f277 : L 5 4 < L 5 3 := bound_forward (hO 3 4 5 6 (by decide) (by decide) (by decide)).2.2.2 f276
  have f278 : 2 ≤ L 5 3 := bound_lower f78 f277
  have f289 : L 0 3 ≤ L 0 2 := bound_compare f133 f217 (by decide)
  have f290 : L 5 3 < L 5 2 := bound_forward (hO 0 2 3 5 (by decide) (by decide) (by decide)).2.1 f289
  have f291 : 3 ≤ L 5 2 := bound_lower f278 f290
  have f309 : L 6 2 ≤ L 6 1 := bound_compare f89 f269 (by decide)
  have f310 : L 5 2 < L 5 1 := bound_forward (hO 1 2 5 6 (by decide) (by decide) (by decide)).2.2.2 f309
  have f312 : L 5 2 ≤ 2 := bound_upper f73 f310
  exact bound_contradiction f291 f312 (by decide)

private theorem leaf_11 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : L 7 6 ≤ 2)
    (b11 : L 0 2 ≤ 2)
    (b12 : L 0 6 ≤ 2)
    (b13 : ¬ L 2 6 ≤ 1)
    (b14 : L 1 0 ≤ 2)
    (b15 : ¬ L 1 6 ≤ 1)
    (b16 : L 0 5 ≤ 2)
    (b17 : ¬ L 0 3 ≤ 2)
    : False := by
  have f0 : 1 ≤ L 0 1 := (hbounds 0 1 (by decide)).1
  have f2 : 1 ≤ L 0 2 := (hbounds 0 2 (by decide)).1
  have f7 : L 0 4 ≤ 3 := (hbounds 0 4 (by decide)).2
  have f87 : L 6 1 ≤ 3 := (hbounds 6 1 (by decide)).2
  have f89 : L 6 2 ≤ 3 := (hbounds 6 2 (by decide)).2
  have f105 : L 7 3 ≤ 3 := (hbounds 7 3 (by decide)).2
  have f108 : 1 ≤ L 7 5 := (hbounds 7 5 (by decide)).1
  have f110 : 1 ≤ L 7 6 := (hbounds 7 6 (by decide)).1
  have f112 : 2 ≤ L 0 4 := bound_from_not_le b0
  have f121 : 2 ≤ L 6 4 := bound_from_not_le b5
  have f128 : L 0 6 ≤ 2 := b12
  have f132 : L 0 5 ≤ 2 := b16
  have f133 : 3 ≤ L 0 3 := bound_from_not_le b17
  have f142 : L 0 4 ≤ L 0 3 := bound_compare f7 f133 (by decide)
  have f143 : L 6 4 < L 6 3 := bound_forward (hO 0 3 4 6 (by decide) (by decide) (by decide)).2.1 f142
  have f144 : 3 ≤ L 6 3 := bound_lower f121 f143
  have f146 : L 0 4 ≤ L 0 3 := bound_compare f7 f133 (by decide)
  have f147 : L 7 4 < L 7 3 := bound_forward (hO 0 3 4 7 (by decide) (by decide) (by decide)).2.1 f146
  have f149 : L 7 4 ≤ 2 := bound_upper f105 f147
  have f156 : L 0 5 ≤ L 0 4 := bound_compare f132 f112 (by decide)
  have f157 : L 7 5 < L 7 4 := bound_forward (hO 0 4 5 7 (by decide) (by decide) (by decide)).2.1 f156
  have f158 : L 7 5 ≤ 1 := bound_upper f149 f157
  have f162 : L 7 5 ≤ L 7 6 := bound_compare f158 f110 (by decide)
  have f163 : L 0 5 < L 0 6 := bound_reverse (hO 0 5 6 7 (by decide) (by decide) (by decide)).2.1 f162
  have f165 : L 0 5 ≤ 1 := bound_upper f128 f163
  have f178 : L 6 2 ≤ L 6 3 := bound_compare f89 f144 (by decide)
  have f179 : L 7 2 < L 7 3 := bound_reverse (hO 2 3 6 7 (by decide) (by decide) (by decide)).2.2.2 f178
  have f180 : L 7 2 ≤ 2 := bound_upper f105 f179
  have f198 : L 0 5 ≤ L 0 1 := bound_compare f165 f0 (by decide)
  have f199 : L 7 5 < L 7 1 := bound_forward (hO 0 1 5 7 (by decide) (by decide) (by decide)).2.1 f198
  have f200 : 2 ≤ L 7 1 := bound_lower f108 f199
  have f204 : L 0 5 ≤ L 0 2 := bound_compare f165 f2 (by decide)
  have f205 : L 7 5 < L 7 2 := bound_forward (hO 0 2 5 7 (by decide) (by decide) (by decide)).2.1 f204
  have f206 : 2 ≤ L 7 2 := bound_lower f108 f205
  have f228 : L 7 2 ≤ L 7 1 := bound_compare f180 f200 (by decide)
  have f229 : L 6 2 < L 6 1 := bound_forward (hO 1 2 6 7 (by decide) (by decide) (by decide)).2.2.2 f228
  have f231 : L 6 2 ≤ 2 := bound_upper f87 f229
  have f246 : L 7 4 ≤ L 7 2 := bound_compare f149 f206 (by decide)
  have f247 : L 6 4 < L 6 2 := bound_forward (hO 2 4 6 7 (by decide) (by decide) (by decide)).2.2.2 f246
  have f249 : L 6 4 ≤ 1 := bound_upper f231 f247
  exact bound_contradiction f121 f249 (by decide)

private theorem leaf_12 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : L 7 6 ≤ 2)
    (b11 : L 0 2 ≤ 2)
    (b12 : L 0 6 ≤ 2)
    (b13 : ¬ L 2 6 ≤ 1)
    (b14 : L 1 0 ≤ 2)
    (b15 : ¬ L 1 6 ≤ 1)
    (b16 : ¬ L 0 5 ≤ 2)
    : False := by
  have f5 : L 0 3 ≤ 3 := (hbounds 0 3 (by decide)).2
  have f7 : L 0 4 ≤ 3 := (hbounds 0 4 (by decide)).2
  have f12 : 1 ≤ L 0 7 := (hbounds 0 7 (by decide)).1
  have f16 : 1 ≤ L 1 2 := (hbounds 1 2 (by decide)).1
  have f18 : 1 ≤ L 1 3 := (hbounds 1 3 (by decide)).1
  have f23 : L 1 5 ≤ 3 := (hbounds 1 5 (by decide)).2
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f39 : L 2 6 ≤ 3 := (hbounds 2 6 (by decide)).2
  have f41 : L 2 7 ≤ 3 := (hbounds 2 7 (by decide)).2
  have f114 : L 1 3 ≤ 2 := b2
  have f115 : 2 ≤ L 1 4 := bound_from_not_le b3
  have f116 : L 1 3 ≤ L 1 4 := bound_compare f114 f115 (by decide)
  have f117 : L 2 3 < L 2 4 := bound_forward (hO 1 2 3 4 (by decide) (by decide) (by decide)).1 f116
  have f118 : 2 ≤ L 2 4 := bound_lower f32 f117
  have f127 : L 0 2 ≤ 2 := b11
  have f131 : 2 ≤ L 1 6 := bound_from_not_le b15
  have f132 : 3 ≤ L 0 5 := bound_from_not_le b16
  have f136 : L 0 4 ≤ L 0 5 := bound_compare f7 f132 (by decide)
  have f137 : L 1 4 < L 1 5 := bound_forward (hO 0 1 4 5 (by decide) (by decide) (by decide)).1 f136
  have f139 : L 1 4 ≤ 2 := bound_upper f23 f137
  have f143 : L 0 4 ≤ L 0 5 := bound_compare f7 f132 (by decide)
  have f144 : L 2 4 < L 2 5 := bound_forward (hO 0 2 4 5 (by decide) (by decide) (by decide)).1 f143
  have f145 : 3 ≤ L 2 5 := bound_lower f118 f144
  have f158 : L 1 4 ≤ L 1 6 := bound_compare f139 f131 (by decide)
  have f159 : L 2 4 < L 2 6 := bound_forward (hO 1 2 4 6 (by decide) (by decide) (by decide)).1 f158
  have f160 : 3 ≤ L 2 6 := bound_lower f118 f159
  have f161 : L 2 6 ≤ L 2 5 := bound_compare f39 f145 (by decide)
  have f162 : L 1 6 < L 1 5 := bound_reverse (hO 1 2 5 6 (by decide) (by decide) (by decide)).1 f161
  have f163 : L 1 6 ≤ 2 := bound_upper f23 f162
  have f167 : L 2 7 ≤ L 2 6 := bound_compare f41 f160 (by decide)
  have f168 : L 1 7 < L 1 6 := bound_reverse (hO 1 2 6 7 (by decide) (by decide) (by decide)).1 f167
  have f169 : L 1 7 ≤ 1 := bound_upper f163 f168
  have f197 : L 1 7 ≤ L 1 3 := bound_compare f169 f18 (by decide)
  have f198 : L 0 7 < L 0 3 := bound_reverse (hO 0 1 3 7 (by decide) (by decide) (by decide)).1 f197
  have f199 : 2 ≤ L 0 3 := bound_lower f12 f198
  have f212 : L 1 7 ≤ L 1 6 := bound_compare f169 f131 (by decide)
  have f213 : L 0 7 < L 0 6 := bound_reverse (hO 0 1 6 7 (by decide) (by decide) (by decide)).1 f212
  have f214 : 2 ≤ L 0 6 := bound_lower f12 f213
  have f240 : L 0 2 ≤ L 0 3 := bound_compare f127 f199 (by decide)
  have f241 : L 1 2 < L 1 3 := bound_forward (hO 0 1 2 3 (by decide) (by decide) (by decide)).1 f240
  have f242 : 2 ≤ L 1 3 := bound_lower f16 f241
  have f246 : L 1 4 ≤ L 1 3 := bound_compare f139 f242 (by decide)
  have f247 : L 0 4 < L 0 3 := bound_reverse (hO 0 1 3 4 (by decide) (by decide) (by decide)).1 f246
  have f249 : L 0 4 ≤ 2 := bound_upper f5 f247
  have f250 : L 0 4 ≤ L 0 6 := bound_compare f249 f214 (by decide)
  have f251 : L 1 4 < L 1 6 := bound_forward (hO 0 1 4 6 (by decide) (by decide) (by decide)).1 f250
  have f253 : L 1 4 ≤ 1 := bound_upper f163 f251
  exact bound_contradiction f115 f253 (by decide)

private theorem leaf_13 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : L 7 6 ≤ 2)
    (b11 : L 0 2 ≤ 2)
    (b12 : L 0 6 ≤ 2)
    (b13 : ¬ L 2 6 ≤ 1)
    (b14 : ¬ L 1 0 ≤ 2)
    : False := by
  have f7 : L 0 4 ≤ 3 := (hbounds 0 4 (by decide)).2
  have f12 : 1 ≤ L 0 7 := (hbounds 0 7 (by decide)).1
  have f21 : L 1 4 ≤ 3 := (hbounds 1 4 (by decide)).2
  have f23 : L 1 5 ≤ 3 := (hbounds 1 5 (by decide)).2
  have f25 : L 1 6 ≤ 3 := (hbounds 1 6 (by decide)).2
  have f27 : L 1 7 ≤ 3 := (hbounds 1 7 (by decide)).2
  have f29 : L 2 0 ≤ 3 := (hbounds 2 0 (by decide)).2
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f40 : 1 ≤ L 2 7 := (hbounds 2 7 (by decide)).1
  have f43 : L 3 0 ≤ 3 := (hbounds 3 0 (by decide)).2
  have f48 : 1 ≤ L 3 4 := (hbounds 3 4 (by decide)).1
  have f50 : 1 ≤ L 3 5 := (hbounds 3 5 (by decide)).1
  have f57 : L 4 0 ≤ 3 := (hbounds 4 0 (by decide)).2
  have f64 : 1 ≤ L 4 5 := (hbounds 4 5 (by decide)).1
  have f114 : L 1 3 ≤ 2 := b2
  have f115 : 2 ≤ L 1 4 := bound_from_not_le b3
  have f116 : L 1 3 ≤ L 1 4 := bound_compare f114 f115 (by decide)
  have f117 : L 2 3 < L 2 4 := bound_forward (hO 1 2 3 4 (by decide) (by decide) (by decide)).1 f116
  have f118 : 2 ≤ L 2 4 := bound_lower f32 f117
  have f129 : 2 ≤ L 2 6 := bound_from_not_le b13
  have f130 : 3 ≤ L 1 0 := bound_from_not_le b14
  have f134 : L 1 4 ≤ L 1 0 := bound_compare f21 f130 (by decide)
  have f135 : L 2 4 < L 2 0 := bound_forward (hO 0 1 2 4 (by decide) (by decide) (by decide)).2.2.1 f134
  have f137 : L 2 4 ≤ 2 := bound_upper f29 f135
  have f138 : L 1 5 ≤ L 1 0 := bound_compare f23 f130 (by decide)
  have f139 : L 2 5 < L 2 0 := bound_forward (hO 0 1 2 5 (by decide) (by decide) (by decide)).2.2.1 f138
  have f140 : L 2 5 ≤ 2 := bound_upper f29 f139
  have f144 : L 1 7 ≤ L 1 0 := bound_compare f27 f130 (by decide)
  have f145 : L 2 7 < L 2 0 := bound_forward (hO 0 1 2 7 (by decide) (by decide) (by decide)).2.2.1 f144
  have f146 : L 2 7 ≤ 2 := bound_upper f29 f145
  have f154 : L 1 6 ≤ L 1 0 := bound_compare f25 f130 (by decide)
  have f155 : L 3 6 < L 3 0 := bound_forward (hO 0 1 3 6 (by decide) (by decide) (by decide)).2.2.1 f154
  have f156 : L 3 6 ≤ 2 := bound_upper f43 f155
  have f167 : L 1 7 ≤ L 1 0 := bound_compare f27 f130 (by decide)
  have f168 : L 4 7 < L 4 0 := bound_forward (hO 0 1 4 7 (by decide) (by decide) (by decide)).2.2.1 f167
  have f169 : L 4 7 ≤ 2 := bound_upper f57 f168
  have f181 : L 2 5 ≤ L 2 4 := bound_compare f140 f118 (by decide)
  have f182 : L 0 5 < L 0 4 := bound_reverse (hO 0 2 4 5 (by decide) (by decide) (by decide)).1 f181
  have f183 : L 0 5 ≤ 2 := bound_upper f7 f182
  have f184 : L 2 7 ≤ L 2 6 := bound_compare f146 f129 (by decide)
  have f185 : L 0 7 < L 0 6 := bound_reverse (hO 0 2 6 7 (by decide) (by decide) (by decide)).1 f184
  have f186 : 2 ≤ L 0 6 := bound_lower f12 f185
  have f188 : L 0 5 ≤ L 0 6 := bound_compare f183 f186 (by decide)
  have f189 : L 3 5 < L 3 6 := bound_forward (hO 0 3 5 6 (by decide) (by decide) (by decide)).1 f188
  have f191 : L 3 5 ≤ 1 := bound_upper f156 f189
  have f192 : L 0 5 ≤ L 0 6 := bound_compare f183 f186 (by decide)
  have f193 : L 4 5 < L 4 6 := bound_forward (hO 0 4 5 6 (by decide) (by decide) (by decide)).1 f192
  have f194 : 2 ≤ L 4 6 := bound_lower f64 f193
  have f221 : L 3 5 ≤ L 3 4 := bound_compare f191 f48 (by decide)
  have f222 : L 2 5 < L 2 4 := bound_reverse (hO 2 3 4 5 (by decide) (by decide) (by decide)).1 f221
  have f223 : L 2 5 ≤ 1 := bound_upper f137 f222
  have f233 : L 2 5 ≤ L 2 7 := bound_compare f223 f40 (by decide)
  have f234 : L 3 5 < L 3 7 := bound_forward (hO 2 3 5 7 (by decide) (by decide) (by decide)).1 f233
  have f235 : 2 ≤ L 3 7 := bound_lower f50 f234
  have f251 : L 3 6 ≤ L 3 7 := bound_compare f156 f235 (by decide)
  have f252 : L 4 6 < L 4 7 := bound_forward (hO 3 4 6 7 (by decide) (by decide) (by decide)).1 f251
  have f254 : L 4 6 ≤ 1 := bound_upper f169 f252
  exact bound_contradiction f194 f254 (by decide)

private theorem leaf_14 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : L 7 6 ≤ 2)
    (b11 : L 0 2 ≤ 2)
    (b12 : ¬ L 0 6 ≤ 2)
    : False := by
  have f5 : L 0 3 ≤ 3 := (hbounds 0 3 (by decide)).2
  have f7 : L 0 4 ≤ 3 := (hbounds 0 4 (by decide)).2
  have f8 : 1 ≤ L 0 5 := (hbounds 0 5 (by decide)).1
  have f9 : L 0 5 ≤ 3 := (hbounds 0 5 (by decide)).2
  have f16 : 1 ≤ L 1 2 := (hbounds 1 2 (by decide)).1
  have f18 : 1 ≤ L 1 3 := (hbounds 1 3 (by decide)).1
  have f25 : L 1 6 ≤ 3 := (hbounds 1 6 (by decide)).2
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f39 : L 2 6 ≤ 3 := (hbounds 2 6 (by decide)).2
  have f89 : L 6 2 ≤ 3 := (hbounds 6 2 (by decide)).2
  have f105 : L 7 3 ≤ 3 := (hbounds 7 3 (by decide)).2
  have f112 : 2 ≤ L 0 4 := bound_from_not_le b0
  have f114 : L 1 3 ≤ 2 := b2
  have f115 : 2 ≤ L 1 4 := bound_from_not_le b3
  have f116 : L 1 3 ≤ L 1 4 := bound_compare f114 f115 (by decide)
  have f117 : L 2 3 < L 2 4 := bound_forward (hO 1 2 3 4 (by decide) (by decide) (by decide)).1 f116
  have f118 : 2 ≤ L 2 4 := bound_lower f32 f117
  have f121 : 2 ≤ L 6 4 := bound_from_not_le b5
  have f124 : 2 ≤ L 7 4 := bound_from_not_le b8
  have f127 : L 0 2 ≤ 2 := b11
  have f128 : 3 ≤ L 0 6 := bound_from_not_le b12
  have f132 : L 0 4 ≤ L 0 6 := bound_compare f7 f128 (by decide)
  have f133 : L 1 4 < L 1 6 := bound_forward (hO 0 1 4 6 (by decide) (by decide) (by decide)).1 f132
  have f135 : L 1 4 ≤ 2 := bound_upper f25 f133
  have f146 : L 0 5 ≤ L 0 6 := bound_compare f9 f128 (by decide)
  have f147 : L 2 5 < L 2 6 := bound_forward (hO 0 2 5 6 (by decide) (by decide) (by decide)).1 f146
  have f148 : L 2 5 ≤ 2 := bound_upper f39 f147
  have f163 : L 2 5 ≤ L 2 4 := bound_compare f148 f118 (by decide)
  have f164 : L 1 5 < L 1 4 := bound_reverse (hO 1 2 4 5 (by decide) (by decide) (by decide)).1 f163
  have f165 : L 1 5 ≤ 1 := bound_upper f135 f164
  have f193 : L 1 5 ≤ L 1 2 := bound_compare f165 f16 (by decide)
  have f194 : L 0 5 < L 0 2 := bound_reverse (hO 0 1 2 5 (by decide) (by decide) (by decide)).1 f193
  have f195 : 2 ≤ L 0 2 := bound_lower f8 f194
  have f203 : L 1 5 ≤ L 1 3 := bound_compare f165 f18 (by decide)
  have f204 : L 0 5 < L 0 3 := bound_reverse (hO 0 1 3 5 (by decide) (by decide) (by decide)).1 f203
  have f205 : 2 ≤ L 0 3 := bound_lower f8 f204
  have f239 : L 0 2 ≤ L 0 3 := bound_compare f127 f205 (by decide)
  have f240 : L 1 2 < L 1 3 := bound_forward (hO 0 1 2 3 (by decide) (by decide) (by decide)).1 f239
  have f241 : 2 ≤ L 1 3 := bound_lower f16 f240
  have f245 : L 1 4 ≤ L 1 3 := bound_compare f135 f241 (by decide)
  have f246 : L 0 4 < L 0 3 := bound_reverse (hO 0 1 3 4 (by decide) (by decide) (by decide)).1 f245
  have f247 : 3 ≤ L 0 3 := bound_lower f112 f246
  have f248 : L 0 4 ≤ 2 := bound_upper f5 f246
  have f263 : L 0 4 ≤ L 0 2 := bound_compare f248 f195 (by decide)
  have f264 : L 7 4 < L 7 2 := bound_forward (hO 0 2 4 7 (by decide) (by decide) (by decide)).2.1 f263
  have f265 : 3 ≤ L 7 2 := bound_lower f124 f264
  have f276 : L 0 4 ≤ L 0 3 := bound_compare f248 f247 (by decide)
  have f277 : L 6 4 < L 6 3 := bound_forward (hO 0 3 4 6 (by decide) (by decide) (by decide)).2.1 f276
  have f278 : 3 ≤ L 6 3 := bound_lower f121 f277
  have f342 : L 7 3 ≤ L 7 2 := bound_compare f105 f265 (by decide)
  have f343 : L 6 3 < L 6 2 := bound_forward (hO 2 3 6 7 (by decide) (by decide) (by decide)).2.2.2 f342
  have f345 : L 6 3 ≤ 2 := bound_upper f89 f343
  exact bound_contradiction f278 f345 (by decide)

private theorem leaf_15 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : L 7 6 ≤ 2)
    (b11 : ¬ L 0 2 ≤ 2)
    (b12 : L 0 3 ≤ 1)
    : False := by
  have f0 : 1 ≤ L 0 1 := (hbounds 0 1 (by decide)).1
  have f5 : L 0 3 ≤ 3 := (hbounds 0 3 (by decide)).2
  have f7 : L 0 4 ≤ 3 := (hbounds 0 4 (by decide)).2
  have f57 : L 4 0 ≤ 3 := (hbounds 4 0 (by decide)).2
  have f62 : 1 ≤ L 4 3 := (hbounds 4 3 (by decide)).1
  have f69 : L 4 7 ≤ 3 := (hbounds 4 7 (by decide)).2
  have f73 : L 5 1 ≤ 3 := (hbounds 5 1 (by decide)).2
  have f76 : 1 ≤ L 5 3 := (hbounds 5 3 (by decide)).1
  have f78 : 1 ≤ L 5 4 := (hbounds 5 4 (by decide)).1
  have f89 : L 6 2 ≤ 3 := (hbounds 6 2 (by decide)).2
  have f96 : 1 ≤ L 6 7 := (hbounds 6 7 (by decide)).1
  have f98 : 1 ≤ L 7 0 := (hbounds 7 0 (by decide)).1
  have f103 : L 7 2 ≤ 3 := (hbounds 7 2 (by decide)).2
  have f104 : 1 ≤ L 7 3 := (hbounds 7 3 (by decide)).1
  have f121 : 2 ≤ L 6 4 := bound_from_not_le b5
  have f127 : 3 ≤ L 0 2 := bound_from_not_le b11
  have f128 : L 0 3 ≤ L 0 2 := bound_compare f5 f127 (by decide)
  have f129 : L 4 3 < L 4 2 := bound_forward (hO 0 2 3 4 (by decide) (by decide) (by decide)).2.1 f128
  have f130 : 2 ≤ L 4 2 := bound_lower f62 f129
  have f136 : L 0 3 ≤ L 0 2 := bound_compare f5 f127 (by decide)
  have f137 : L 6 3 < L 6 2 := bound_forward (hO 0 2 3 6 (by decide) (by decide) (by decide)).2.1 f136
  have f139 : L 6 3 ≤ 2 := bound_upper f89 f137
  have f147 : L 0 4 ≤ L 0 2 := bound_compare f7 f127 (by decide)
  have f148 : L 6 4 < L 6 2 := bound_forward (hO 0 2 4 6 (by decide) (by decide) (by decide)).2.1 f147
  have f149 : 3 ≤ L 6 2 := bound_lower f121 f148
  have f150 : L 6 4 ≤ 2 := bound_upper f89 f148
  have f151 : L 0 4 ≤ L 0 2 := bound_compare f7 f127 (by decide)
  have f152 : L 7 4 < L 7 2 := bound_forward (hO 0 2 4 7 (by decide) (by decide) (by decide)).2.1 f151
  have f154 : L 7 4 ≤ 2 := bound_upper f103 f152
  have f164 : L 6 3 ≤ L 6 4 := bound_compare f139 f121 (by decide)
  have f165 : L 7 3 < L 7 4 := bound_reverse (hO 3 4 6 7 (by decide) (by decide) (by decide)).2.2.2 f164
  have f166 : L 7 3 ≤ 1 := bound_upper f154 f165
  have f176 : L 7 3 ≤ L 7 0 := bound_compare f166 f98 (by decide)
  have f177 : L 5 3 < L 5 0 := bound_forward (hO 0 3 5 7 (by decide) (by decide) (by decide)).2.2.2 f176
  have f178 : 2 ≤ L 5 0 := bound_lower f76 f177
  have f206 : L 0 3 ≤ 1 := b12
  have f210 : L 0 3 ≤ L 0 1 := bound_compare f206 f0 (by decide)
  have f211 : L 7 3 < L 7 1 := bound_forward (hO 0 1 3 7 (by decide) (by decide) (by decide)).2.1 f210
  have f212 : 2 ≤ L 7 1 := bound_lower f104 f211
  have f216 : L 7 4 ≤ L 7 1 := bound_compare f154 f212 (by decide)
  have f217 : L 6 4 < L 6 1 := bound_forward (hO 1 4 6 7 (by decide) (by decide) (by decide)).2.2.2 f216
  have f218 : 3 ≤ L 6 1 := bound_lower f121 f217
  have f226 : L 6 2 ≤ L 6 1 := bound_compare f89 f218 (by decide)
  have f227 : L 4 2 < L 4 1 := bound_forward (hO 1 2 4 6 (by decide) (by decide) (by decide)).2.2.2 f226
  have f228 : 3 ≤ L 4 1 := bound_lower f130 f227
  have f230 : L 6 2 ≤ L 6 1 := bound_compare f89 f218 (by decide)
  have f231 : L 5 2 < L 5 1 := bound_forward (hO 1 2 5 6 (by decide) (by decide) (by decide)).2.2.2 f230
  have f233 : L 5 2 ≤ 2 := bound_upper f73 f231
  have f246 : L 6 3 ≤ L 6 2 := bound_compare f139 f149 (by decide)
  have f247 : L 5 3 < L 5 2 := bound_forward (hO 2 3 5 6 (by decide) (by decide) (by decide)).2.2.2 f246
  have f248 : L 5 3 ≤ 1 := bound_upper f233 f247
  have f255 : L 5 3 ≤ L 5 4 := bound_compare f248 f78 (by decide)
  have f256 : L 6 3 < L 6 4 := bound_reverse (hO 3 4 5 6 (by decide) (by decide) (by decide)).2.2.2 f255
  have f257 : L 6 3 ≤ 1 := bound_upper f150 f256
  have f261 : L 6 3 ≤ L 6 7 := bound_compare f257 f96 (by decide)
  have f262 : L 5 3 < L 5 7 := bound_reverse (hO 3 5 6 7 (by decide) (by decide) (by decide)).2.2.1 f261
  have f263 : 2 ≤ L 5 7 := bound_lower f76 f262
  have f267 : L 4 0 ≤ L 4 1 := bound_compare f57 f228 (by decide)
  have f268 : L 5 0 < L 5 1 := bound_reverse (hO 0 1 4 5 (by decide) (by decide) (by decide)).2.2.2 f267
  have f269 : L 5 0 ≤ 2 := bound_upper f73 f268
  have f279 : L 5 2 ≤ L 5 0 := bound_compare f233 f178 (by decide)
  have f280 : L 4 2 < L 4 0 := bound_forward (hO 0 2 4 5 (by decide) (by decide) (by decide)).2.2.2 f279
  have f281 : 3 ≤ L 4 0 := bound_lower f130 f280
  have f296 : L 4 7 ≤ L 4 0 := bound_compare f69 f281 (by decide)
  have f297 : L 5 7 < L 5 0 := bound_forward (hO 0 4 5 7 (by decide) (by decide) (by decide)).2.2.1 f296
  have f299 : L 5 7 ≤ 1 := bound_upper f269 f297
  exact bound_contradiction f263 f299 (by decide)

private theorem leaf_16 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : L 7 6 ≤ 2)
    (b11 : ¬ L 0 2 ≤ 2)
    (b12 : ¬ L 0 3 ≤ 1)
    : False := by
  have f5 : L 0 3 ≤ 3 := (hbounds 0 3 (by decide)).2
  have f7 : L 0 4 ≤ 3 := (hbounds 0 4 (by decide)).2
  have f9 : L 0 5 ≤ 3 := (hbounds 0 5 (by decide)).2
  have f11 : L 0 6 ≤ 3 := (hbounds 0 6 (by decide)).2
  have f89 : L 6 2 ≤ 3 := (hbounds 6 2 (by decide)).2
  have f103 : L 7 2 ≤ 3 := (hbounds 7 2 (by decide)).2
  have f108 : 1 ≤ L 7 5 := (hbounds 7 5 (by decide)).1
  have f110 : 1 ≤ L 7 6 := (hbounds 7 6 (by decide)).1
  have f121 : 2 ≤ L 6 4 := bound_from_not_le b5
  have f127 : 3 ≤ L 0 2 := bound_from_not_le b11
  have f136 : L 0 3 ≤ L 0 2 := bound_compare f5 f127 (by decide)
  have f137 : L 6 3 < L 6 2 := bound_forward (hO 0 2 3 6 (by decide) (by decide) (by decide)).2.1 f136
  have f139 : L 6 3 ≤ 2 := bound_upper f89 f137
  have f151 : L 0 4 ≤ L 0 2 := bound_compare f7 f127 (by decide)
  have f152 : L 7 4 < L 7 2 := bound_forward (hO 0 2 4 7 (by decide) (by decide) (by decide)).2.1 f151
  have f154 : L 7 4 ≤ 2 := bound_upper f103 f152
  have f164 : L 6 3 ≤ L 6 4 := bound_compare f139 f121 (by decide)
  have f165 : L 7 3 < L 7 4 := bound_reverse (hO 3 4 6 7 (by decide) (by decide) (by decide)).2.2.2 f164
  have f166 : L 7 3 ≤ 1 := bound_upper f154 f165
  have f206 : 2 ≤ L 0 3 := bound_from_not_le b12
  have f207 : L 6 3 ≤ L 6 4 := bound_compare f139 f121 (by decide)
  have f208 : L 0 3 < L 0 4 := bound_reverse (hO 0 3 4 6 (by decide) (by decide) (by decide)).2.1 f207
  have f209 : 3 ≤ L 0 4 := bound_lower f206 f208
  have f210 : L 7 3 ≤ L 7 5 := bound_compare f166 f108 (by decide)
  have f211 : L 0 3 < L 0 5 := bound_reverse (hO 0 3 5 7 (by decide) (by decide) (by decide)).2.1 f210
  have f212 : 3 ≤ L 0 5 := bound_lower f206 f211
  have f220 : L 0 5 ≤ L 0 4 := bound_compare f9 f209 (by decide)
  have f221 : L 7 5 < L 7 4 := bound_forward (hO 0 4 5 7 (by decide) (by decide) (by decide)).2.1 f220
  have f222 : L 7 5 ≤ 1 := bound_upper f154 f221
  have f226 : L 0 6 ≤ L 0 5 := bound_compare f11 f212 (by decide)
  have f227 : L 7 6 < L 7 5 := bound_forward (hO 0 5 6 7 (by decide) (by decide) (by decide)).2.1 f226
  have f229 : L 7 6 ≤ 0 := bound_upper f222 f227
  exact bound_contradiction f110 f229 (by decide)

private theorem leaf_17 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : L 7 5 ≤ 2)
    (b10 : ¬ L 7 6 ≤ 2)
    : False := by
  have f11 : L 0 6 ≤ 3 := (hbounds 0 6 (by decide)).2
  have f12 : 1 ≤ L 0 7 := (hbounds 0 7 (by decide)).1
  have f22 : 1 ≤ L 1 5 := (hbounds 1 5 (by decide)).1
  have f25 : L 1 6 ≤ 3 := (hbounds 1 6 (by decide)).2
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f39 : L 2 6 ≤ 3 := (hbounds 2 6 (by decide)).2
  have f48 : 1 ≤ L 3 4 := (hbounds 3 4 (by decide)).1
  have f55 : L 3 7 ≤ 3 := (hbounds 3 7 (by decide)).2
  have f105 : L 7 3 ≤ 3 := (hbounds 7 3 (by decide)).2
  have f107 : L 7 4 ≤ 3 := (hbounds 7 4 (by decide)).2
  have f112 : 2 ≤ L 0 4 := bound_from_not_le b0
  have f114 : L 1 3 ≤ 2 := b2
  have f115 : 2 ≤ L 1 4 := bound_from_not_le b3
  have f116 : L 1 3 ≤ L 1 4 := bound_compare f114 f115 (by decide)
  have f117 : L 2 3 < L 2 4 := bound_forward (hO 1 2 3 4 (by decide) (by decide) (by decide)).1 f116
  have f118 : 2 ≤ L 2 4 := bound_lower f32 f117
  have f125 : L 7 5 ≤ 2 := b9
  have f126 : 3 ≤ L 7 6 := bound_from_not_le b10
  have f133 : L 7 3 ≤ L 7 6 := bound_compare f105 f126 (by decide)
  have f134 : L 0 3 < L 0 6 := bound_reverse (hO 0 3 6 7 (by decide) (by decide) (by decide)).2.1 f133
  have f135 : L 0 3 ≤ 2 := bound_upper f11 f134
  have f136 : L 7 4 ≤ L 7 6 := bound_compare f107 f126 (by decide)
  have f137 : L 0 4 < L 0 6 := bound_reverse (hO 0 4 6 7 (by decide) (by decide) (by decide)).2.1 f136
  have f139 : L 0 4 ≤ 2 := bound_upper f11 f137
  have f146 : L 7 4 ≤ L 7 6 := bound_compare f107 f126 (by decide)
  have f147 : L 1 4 < L 1 6 := bound_reverse (hO 1 4 6 7 (by decide) (by decide) (by decide)).2.1 f146
  have f149 : L 1 4 ≤ 2 := bound_upper f25 f147
  have f150 : L 7 5 ≤ L 7 6 := bound_compare f125 f126 (by decide)
  have f151 : L 1 5 < L 1 6 := bound_reverse (hO 1 5 6 7 (by decide) (by decide) (by decide)).2.1 f150
  have f152 : L 1 5 ≤ 2 := bound_upper f25 f151
  have f156 : L 7 4 ≤ L 7 6 := bound_compare f107 f126 (by decide)
  have f157 : L 2 4 < L 2 6 := bound_reverse (hO 2 4 6 7 (by decide) (by decide) (by decide)).2.1 f156
  have f158 : 3 ≤ L 2 6 := bound_lower f118 f157
  have f159 : L 2 4 ≤ 2 := bound_upper f39 f157
  have f160 : L 7 5 ≤ L 7 6 := bound_compare f125 f126 (by decide)
  have f161 : L 2 5 < L 2 6 := bound_reverse (hO 2 5 6 7 (by decide) (by decide) (by decide)).2.1 f160
  have f162 : L 2 5 ≤ 2 := bound_upper f39 f161
  have f180 : L 0 3 ≤ L 0 4 := bound_compare f135 f112 (by decide)
  have f181 : L 1 3 < L 1 4 := bound_forward (hO 0 1 3 4 (by decide) (by decide) (by decide)).1 f180
  have f182 : L 1 3 ≤ 1 := bound_upper f149 f181
  have f183 : L 1 5 ≤ L 1 4 := bound_compare f152 f115 (by decide)
  have f184 : L 0 5 < L 0 4 := bound_reverse (hO 0 1 4 5 (by decide) (by decide) (by decide)).1 f183
  have f185 : L 0 5 ≤ 1 := bound_upper f139 f184
  have f189 : L 0 5 ≤ L 0 7 := bound_compare f185 f12 (by decide)
  have f190 : L 1 5 < L 1 7 := bound_forward (hO 0 1 5 7 (by decide) (by decide) (by decide)).1 f189
  have f191 : 2 ≤ L 1 7 := bound_lower f22 f190
  have f223 : L 1 3 ≤ L 1 5 := bound_compare f182 f22 (by decide)
  have f224 : L 2 3 < L 2 5 := bound_forward (hO 1 2 3 5 (by decide) (by decide) (by decide)).1 f223
  have f225 : 2 ≤ L 2 5 := bound_lower f32 f224
  have f241 : L 1 4 ≤ L 1 7 := bound_compare f149 f191 (by decide)
  have f242 : L 2 4 < L 2 7 := bound_forward (hO 1 2 4 7 (by decide) (by decide) (by decide)).1 f241
  have f243 : 3 ≤ L 2 7 := bound_lower f118 f242
  have f268 : L 2 4 ≤ L 2 5 := bound_compare f159 f225 (by decide)
  have f269 : L 3 4 < L 3 5 := bound_forward (hO 2 3 4 5 (by decide) (by decide) (by decide)).1 f268
  have f270 : 2 ≤ L 3 5 := bound_lower f48 f269
  have f272 : L 2 5 ≤ L 2 6 := bound_compare f162 f158 (by decide)
  have f273 : L 3 5 < L 3 6 := bound_forward (hO 2 3 5 6 (by decide) (by decide) (by decide)).1 f272
  have f274 : 3 ≤ L 3 6 := bound_lower f270 f273
  have f278 : L 2 6 ≤ L 2 7 := bound_compare f39 f243 (by decide)
  have f279 : L 3 6 < L 3 7 := bound_forward (hO 2 3 6 7 (by decide) (by decide) (by decide)).1 f278
  have f281 : L 3 6 ≤ 2 := bound_upper f55 f279
  exact bound_contradiction f274 f281 (by decide)

private theorem leaf_18 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : L 6 5 ≤ 2)
    (b8 : ¬ L 7 4 ≤ 1)
    (b9 : ¬ L 7 5 ≤ 2)
    : False := by
  have f9 : L 0 5 ≤ 3 := (hbounds 0 5 (by decide)).2
  have f10 : 1 ≤ L 0 6 := (hbounds 0 6 (by decide)).1
  have f12 : 1 ≤ L 0 7 := (hbounds 0 7 (by decide)).1
  have f16 : 1 ≤ L 1 2 := (hbounds 1 2 (by decide)).1
  have f18 : 1 ≤ L 1 3 := (hbounds 1 3 (by decide)).1
  have f23 : L 1 5 ≤ 3 := (hbounds 1 5 (by decide)).2
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f39 : L 2 6 ≤ 3 := (hbounds 2 6 (by decide)).2
  have f41 : L 2 7 ≤ 3 := (hbounds 2 7 (by decide)).2
  have f103 : L 7 2 ≤ 3 := (hbounds 7 2 (by decide)).2
  have f105 : L 7 3 ≤ 3 := (hbounds 7 3 (by decide)).2
  have f107 : L 7 4 ≤ 3 := (hbounds 7 4 (by decide)).2
  have f112 : 2 ≤ L 0 4 := bound_from_not_le b0
  have f114 : L 1 3 ≤ 2 := b2
  have f115 : 2 ≤ L 1 4 := bound_from_not_le b3
  have f116 : L 1 3 ≤ L 1 4 := bound_compare f114 f115 (by decide)
  have f117 : L 2 3 < L 2 4 := bound_forward (hO 1 2 3 4 (by decide) (by decide) (by decide)).1 f116
  have f118 : 2 ≤ L 2 4 := bound_lower f32 f117
  have f125 : 3 ≤ L 7 5 := bound_from_not_le b9
  have f129 : L 7 2 ≤ L 7 5 := bound_compare f103 f125 (by decide)
  have f130 : L 0 2 < L 0 5 := bound_reverse (hO 0 2 5 7 (by decide) (by decide) (by decide)).2.1 f129
  have f131 : L 0 2 ≤ 2 := bound_upper f9 f130
  have f132 : L 7 3 ≤ L 7 5 := bound_compare f105 f125 (by decide)
  have f133 : L 0 3 < L 0 5 := bound_reverse (hO 0 3 5 7 (by decide) (by decide) (by decide)).2.1 f132
  have f134 : L 0 3 ≤ 2 := bound_upper f9 f133
  have f135 : L 7 4 ≤ L 7 5 := bound_compare f107 f125 (by decide)
  have f136 : L 0 4 < L 0 5 := bound_reverse (hO 0 4 5 7 (by decide) (by decide) (by decide)).2.1 f135
  have f138 : L 0 4 ≤ 2 := bound_upper f9 f136
  have f145 : L 7 4 ≤ L 7 5 := bound_compare f107 f125 (by decide)
  have f146 : L 1 4 < L 1 5 := bound_reverse (hO 1 4 5 7 (by decide) (by decide) (by decide)).2.1 f145
  have f148 : L 1 4 ≤ 2 := bound_upper f23 f146
  have f152 : L 7 4 ≤ L 7 5 := bound_compare f107 f125 (by decide)
  have f153 : L 2 4 < L 2 5 := bound_reverse (hO 2 4 5 7 (by decide) (by decide) (by decide)).2.1 f152
  have f154 : 3 ≤ L 2 5 := bound_lower f118 f153
  have f166 : L 0 3 ≤ L 0 4 := bound_compare f134 f112 (by decide)
  have f167 : L 1 3 < L 1 4 := bound_forward (hO 0 1 3 4 (by decide) (by decide) (by decide)).1 f166
  have f168 : L 1 3 ≤ 1 := bound_upper f148 f167
  have f197 : L 2 6 ≤ L 2 5 := bound_compare f39 f154 (by decide)
  have f198 : L 1 6 < L 1 5 := bound_reverse (hO 1 2 5 6 (by decide) (by decide) (by decide)).1 f197
  have f199 : L 1 6 ≤ 2 := bound_upper f23 f198
  have f200 : L 2 7 ≤ L 2 5 := bound_compare f41 f154 (by decide)
  have f201 : L 1 7 < L 1 5 := bound_reverse (hO 1 2 5 7 (by decide) (by decide) (by decide)).1 f200
  have f202 : L 1 7 ≤ 2 := bound_upper f23 f201
  have f209 : L 1 3 ≤ L 1 2 := bound_compare f168 f16 (by decide)
  have f210 : L 0 3 < L 0 2 := bound_reverse (hO 0 1 2 3 (by decide) (by decide) (by decide)).1 f209
  have f212 : L 0 3 ≤ 1 := bound_upper f131 f210
  have f222 : L 0 3 ≤ L 0 6 := bound_compare f212 f10 (by decide)
  have f223 : L 1 3 < L 1 6 := bound_forward (hO 0 1 3 6 (by decide) (by decide) (by decide)).1 f222
  have f224 : 2 ≤ L 1 6 := bound_lower f18 f223
  have f234 : L 1 6 ≤ L 1 4 := bound_compare f199 f115 (by decide)
  have f235 : L 0 6 < L 0 4 := bound_reverse (hO 0 1 4 6 (by decide) (by decide) (by decide)).1 f234
  have f236 : L 0 6 ≤ 1 := bound_upper f138 f235
  have f240 : L 0 6 ≤ L 0 7 := bound_compare f236 f12 (by decide)
  have f241 : L 1 6 < L 1 7 := bound_forward (hO 0 1 6 7 (by decide) (by decide) (by decide)).1 f240
  have f243 : L 1 6 ≤ 1 := bound_upper f202 f241
  exact bound_contradiction f224 f243 (by decide)

private theorem leaf_19 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : L 0 1 ≤ 2)
    (b7 : ¬ L 6 5 ≤ 2)
    : False := by
  have f9 : L 0 5 ≤ 3 := (hbounds 0 5 (by decide)).2
  have f12 : 1 ≤ L 0 7 := (hbounds 0 7 (by decide)).1
  have f16 : 1 ≤ L 1 2 := (hbounds 1 2 (by decide)).1
  have f18 : 1 ≤ L 1 3 := (hbounds 1 3 (by decide)).1
  have f23 : L 1 5 ≤ 3 := (hbounds 1 5 (by decide)).2
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f39 : L 2 6 ≤ 3 := (hbounds 2 6 (by decide)).2
  have f41 : L 2 7 ≤ 3 := (hbounds 2 7 (by decide)).2
  have f89 : L 6 2 ≤ 3 := (hbounds 6 2 (by decide)).2
  have f91 : L 6 3 ≤ 3 := (hbounds 6 3 (by decide)).2
  have f93 : L 6 4 ≤ 3 := (hbounds 6 4 (by decide)).2
  have f109 : L 7 5 ≤ 3 := (hbounds 7 5 (by decide)).2
  have f110 : 1 ≤ L 7 6 := (hbounds 7 6 (by decide)).1
  have f112 : 2 ≤ L 0 4 := bound_from_not_le b0
  have f114 : L 1 3 ≤ 2 := b2
  have f115 : 2 ≤ L 1 4 := bound_from_not_le b3
  have f116 : L 1 3 ≤ L 1 4 := bound_compare f114 f115 (by decide)
  have f117 : L 2 3 < L 2 4 := bound_forward (hO 1 2 3 4 (by decide) (by decide) (by decide)).1 f116
  have f118 : 2 ≤ L 2 4 := bound_lower f32 f117
  have f123 : 3 ≤ L 6 5 := bound_from_not_le b7
  have f130 : L 6 3 ≤ L 6 5 := bound_compare f91 f123 (by decide)
  have f131 : L 0 3 < L 0 5 := bound_reverse (hO 0 3 5 6 (by decide) (by decide) (by decide)).2.1 f130
  have f132 : L 0 3 ≤ 2 := bound_upper f9 f131
  have f133 : L 6 4 ≤ L 6 5 := bound_compare f93 f123 (by decide)
  have f134 : L 0 4 < L 0 5 := bound_reverse (hO 0 4 5 6 (by decide) (by decide) (by decide)).2.1 f133
  have f136 : L 0 4 ≤ 2 := bound_upper f9 f134
  have f147 : L 6 4 ≤ L 6 5 := bound_compare f93 f123 (by decide)
  have f148 : L 1 4 < L 1 5 := bound_reverse (hO 1 4 5 6 (by decide) (by decide) (by decide)).2.1 f147
  have f150 : L 1 4 ≤ 2 := bound_upper f23 f148
  have f157 : L 6 4 ≤ L 6 5 := bound_compare f93 f123 (by decide)
  have f158 : L 2 4 < L 2 5 := bound_reverse (hO 2 4 5 6 (by decide) (by decide) (by decide)).2.1 f157
  have f159 : 3 ≤ L 2 5 := bound_lower f118 f158
  have f161 : L 6 2 ≤ L 6 5 := bound_compare f89 f123 (by decide)
  have f162 : L 7 2 < L 7 5 := bound_reverse (hO 2 5 6 7 (by decide) (by decide) (by decide)).2.2.2 f161
  have f163 : L 7 2 ≤ 2 := bound_upper f109 f162
  have f180 : L 0 3 ≤ L 0 4 := bound_compare f132 f112 (by decide)
  have f181 : L 1 3 < L 1 4 := bound_forward (hO 0 1 3 4 (by decide) (by decide) (by decide)).1 f180
  have f182 : L 1 3 ≤ 1 := bound_upper f150 f181
  have f211 : L 1 3 ≤ L 1 2 := bound_compare f182 f16 (by decide)
  have f212 : L 7 3 < L 7 2 := bound_forward (hO 1 2 3 7 (by decide) (by decide) (by decide)).2.1 f211
  have f214 : L 7 3 ≤ 1 := bound_upper f163 f212
  have f215 : L 2 6 ≤ L 2 5 := bound_compare f39 f159 (by decide)
  have f216 : L 1 6 < L 1 5 := bound_reverse (hO 1 2 5 6 (by decide) (by decide) (by decide)).1 f215
  have f217 : L 1 6 ≤ 2 := bound_upper f23 f216
  have f218 : L 2 7 ≤ L 2 5 := bound_compare f41 f159 (by decide)
  have f219 : L 1 7 < L 1 5 := bound_reverse (hO 1 2 5 7 (by decide) (by decide) (by decide)).1 f218
  have f220 : L 1 7 ≤ 2 := bound_upper f23 f219
  have f227 : L 7 3 ≤ L 7 6 := bound_compare f214 f110 (by decide)
  have f228 : L 1 3 < L 1 6 := bound_reverse (hO 1 3 6 7 (by decide) (by decide) (by decide)).2.1 f227
  have f229 : 2 ≤ L 1 6 := bound_lower f18 f228
  have f265 : L 1 6 ≤ L 1 4 := bound_compare f217 f115 (by decide)
  have f266 : L 0 6 < L 0 4 := bound_reverse (hO 0 1 4 6 (by decide) (by decide) (by decide)).1 f265
  have f267 : L 0 6 ≤ 1 := bound_upper f136 f266
  have f271 : L 0 6 ≤ L 0 7 := bound_compare f267 f12 (by decide)
  have f272 : L 1 6 < L 1 7 := bound_forward (hO 0 1 6 7 (by decide) (by decide) (by decide)).1 f271
  have f274 : L 1 6 ≤ 1 := bound_upper f220 f272
  exact bound_contradiction f229 f274 (by decide)

private theorem leaf_20 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : L 0 7 ≤ 2)
    (b5 : ¬ L 6 4 ≤ 1)
    (b6 : ¬ L 0 1 ≤ 2)
    : False := by
  have f2 : 1 ≤ L 0 2 := (hbounds 0 2 (by decide)).1
  have f3 : L 0 2 ≤ 3 := (hbounds 0 2 (by decide)).2
  have f5 : L 0 3 ≤ 3 := (hbounds 0 3 (by decide)).2
  have f7 : L 0 4 ≤ 3 := (hbounds 0 4 (by decide)).2
  have f9 : L 0 5 ≤ 3 := (hbounds 0 5 (by decide)).2
  have f11 : L 0 6 ≤ 3 := (hbounds 0 6 (by decide)).2
  have f87 : L 6 1 ≤ 3 := (hbounds 6 1 (by decide)).2
  have f101 : L 7 1 ≤ 3 := (hbounds 7 1 (by decide)).2
  have f104 : 1 ≤ L 7 3 := (hbounds 7 3 (by decide)).1
  have f108 : 1 ≤ L 7 5 := (hbounds 7 5 (by decide)).1
  have f110 : 1 ≤ L 7 6 := (hbounds 7 6 (by decide)).1
  have f121 : 2 ≤ L 6 4 := bound_from_not_le b5
  have f122 : 3 ≤ L 0 1 := bound_from_not_le b6
  have f135 : L 0 2 ≤ L 0 1 := bound_compare f3 f122 (by decide)
  have f136 : L 6 2 < L 6 1 := bound_forward (hO 0 1 2 6 (by decide) (by decide) (by decide)).2.1 f135
  have f138 : L 6 2 ≤ 2 := bound_upper f87 f136
  have f149 : L 0 3 ≤ L 0 1 := bound_compare f5 f122 (by decide)
  have f150 : L 6 3 < L 6 1 := bound_forward (hO 0 1 3 6 (by decide) (by decide) (by decide)).2.1 f149
  have f151 : L 6 3 ≤ 2 := bound_upper f87 f150
  have f162 : L 0 4 ≤ L 0 1 := bound_compare f7 f122 (by decide)
  have f163 : L 7 4 < L 7 1 := bound_forward (hO 0 1 4 7 (by decide) (by decide) (by decide)).2.1 f162
  have f164 : L 7 4 ≤ 2 := bound_upper f101 f163
  have f183 : L 6 2 ≤ L 6 4 := bound_compare f138 f121 (by decide)
  have f184 : L 7 2 < L 7 4 := bound_reverse (hO 2 4 6 7 (by decide) (by decide) (by decide)).2.2.2 f183
  have f186 : L 7 2 ≤ 1 := bound_upper f164 f184
  have f187 : L 6 3 ≤ L 6 4 := bound_compare f151 f121 (by decide)
  have f188 : L 7 3 < L 7 4 := bound_reverse (hO 3 4 6 7 (by decide) (by decide) (by decide)).2.2.2 f187
  have f189 : L 7 3 ≤ 1 := bound_upper f164 f188
  have f196 : L 7 2 ≤ L 7 3 := bound_compare f186 f104 (by decide)
  have f197 : L 0 2 < L 0 3 := bound_reverse (hO 0 2 3 7 (by decide) (by decide) (by decide)).2.1 f196
  have f198 : 2 ≤ L 0 3 := bound_lower f2 f197
  have f218 : L 6 3 ≤ L 6 4 := bound_compare f151 f121 (by decide)
  have f219 : L 0 3 < L 0 4 := bound_reverse (hO 0 3 4 6 (by decide) (by decide) (by decide)).2.1 f218
  have f220 : 3 ≤ L 0 4 := bound_lower f198 f219
  have f221 : L 7 3 ≤ L 7 5 := bound_compare f189 f108 (by decide)
  have f222 : L 0 3 < L 0 5 := bound_reverse (hO 0 3 5 7 (by decide) (by decide) (by decide)).2.1 f221
  have f223 : 3 ≤ L 0 5 := bound_lower f198 f222
  have f231 : L 0 5 ≤ L 0 4 := bound_compare f9 f220 (by decide)
  have f232 : L 7 5 < L 7 4 := bound_forward (hO 0 4 5 7 (by decide) (by decide) (by decide)).2.1 f231
  have f233 : L 7 5 ≤ 1 := bound_upper f164 f232
  have f237 : L 0 6 ≤ L 0 5 := bound_compare f11 f223 (by decide)
  have f238 : L 7 6 < L 7 5 := bound_forward (hO 0 5 6 7 (by decide) (by decide) (by decide)).2.1 f237
  have f240 : L 7 6 ≤ 0 := bound_upper f233 f238
  exact bound_contradiction f110 f240 (by decide)

private theorem leaf_21 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : L 1 3 ≤ 2)
    (b3 : ¬ L 1 4 ≤ 1)
    (b4 : ¬ L 0 7 ≤ 2)
    : False := by
  have f7 : L 0 4 ≤ 3 := (hbounds 0 4 (by decide)).2
  have f9 : L 0 5 ≤ 3 := (hbounds 0 5 (by decide)).2
  have f11 : L 0 6 ≤ 3 := (hbounds 0 6 (by decide)).2
  have f14 : 1 ≤ L 1 0 := (hbounds 1 0 (by decide)).1
  have f24 : 1 ≤ L 1 6 := (hbounds 1 6 (by decide)).1
  have f27 : L 1 7 ≤ 3 := (hbounds 1 7 (by decide)).2
  have f32 : 1 ≤ L 2 3 := (hbounds 2 3 (by decide)).1
  have f36 : 1 ≤ L 2 5 := (hbounds 2 5 (by decide)).1
  have f41 : L 2 7 ≤ 3 := (hbounds 2 7 (by decide)).2
  have f43 : L 3 0 ≤ 3 := (hbounds 3 0 (by decide)).2
  have f50 : 1 ≤ L 3 5 := (hbounds 3 5 (by decide)).1
  have f114 : L 1 3 ≤ 2 := b2
  have f115 : 2 ≤ L 1 4 := bound_from_not_le b3
  have f116 : L 1 3 ≤ L 1 4 := bound_compare f114 f115 (by decide)
  have f117 : L 2 3 < L 2 4 := bound_forward (hO 1 2 3 4 (by decide) (by decide) (by decide)).1 f116
  have f118 : 2 ≤ L 2 4 := bound_lower f32 f117
  have f120 : 3 ≤ L 0 7 := bound_from_not_le b4
  have f124 : L 0 4 ≤ L 0 7 := bound_compare f7 f120 (by decide)
  have f125 : L 1 4 < L 1 7 := bound_forward (hO 0 1 4 7 (by decide) (by decide) (by decide)).1 f124
  have f126 : 3 ≤ L 1 7 := bound_lower f115 f125
  have f127 : L 1 4 ≤ 2 := bound_upper f27 f125
  have f141 : L 0 5 ≤ L 0 7 := bound_compare f9 f120 (by decide)
  have f142 : L 2 5 < L 2 7 := bound_forward (hO 0 2 5 7 (by decide) (by decide) (by decide)).1 f141
  have f143 : L 2 5 ≤ 2 := bound_upper f41 f142
  have f144 : L 0 6 ≤ L 0 7 := bound_compare f11 f120 (by decide)
  have f145 : L 2 6 < L 2 7 := bound_forward (hO 0 2 6 7 (by decide) (by decide) (by decide)).1 f144
  have f146 : L 2 6 ≤ 2 := bound_upper f41 f145
  have f171 : L 2 5 ≤ L 2 4 := bound_compare f143 f118 (by decide)
  have f172 : L 1 5 < L 1 4 := bound_reverse (hO 1 2 4 5 (by decide) (by decide) (by decide)).1 f171
  have f173 : L 1 5 ≤ 1 := bound_upper f127 f172
  have f174 : L 2 6 ≤ L 2 4 := bound_compare f146 f118 (by decide)
  have f175 : L 1 6 < L 1 4 := bound_reverse (hO 1 2 4 6 (by decide) (by decide) (by decide)).1 f174
  have f176 : L 1 6 ≤ 1 := bound_upper f127 f175
  have f177 : L 1 5 ≤ L 1 6 := bound_compare f173 f24 (by decide)
  have f178 : L 2 5 < L 2 6 := bound_forward (hO 1 2 5 6 (by decide) (by decide) (by decide)).1 f177
  have f179 : 2 ≤ L 2 6 := bound_lower f36 f178
  have f192 : L 1 5 ≤ L 1 6 := bound_compare f173 f24 (by decide)
  have f193 : L 3 5 < L 3 6 := bound_forward (hO 1 3 5 6 (by decide) (by decide) (by decide)).1 f192
  have f194 : 2 ≤ L 3 6 := bound_lower f50 f193
  have f202 : L 1 6 ≤ L 1 7 := bound_compare f176 f126 (by decide)
  have f203 : L 3 6 < L 3 7 := bound_forward (hO 1 3 6 7 (by decide) (by decide) (by decide)).1 f202
  have f204 : 3 ≤ L 3 7 := bound_lower f194 f203
  have f261 : L 1 6 ≤ L 1 0 := bound_compare f176 f14 (by decide)
  have f262 : L 2 6 < L 2 0 := bound_forward (hO 0 1 2 6 (by decide) (by decide) (by decide)).2.2.1 f261
  have f263 : 3 ≤ L 2 0 := bound_lower f179 f262
  have f301 : L 2 7 ≤ L 2 0 := bound_compare f41 f263 (by decide)
  have f302 : L 3 7 < L 3 0 := bound_forward (hO 0 2 3 7 (by decide) (by decide) (by decide)).2.2.1 f301
  have f304 : L 3 7 ≤ 2 := bound_upper f43 f302
  exact bound_contradiction f204 f304 (by decide)

private theorem leaf_22 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : L 1 2 ≤ 2)
    (b2 : ¬ L 1 3 ≤ 2)
    : False := by
  have f0 : 1 ≤ L 0 1 := (hbounds 0 1 (by decide)).1
  have f2 : 1 ≤ L 0 2 := (hbounds 0 2 (by decide)).1
  have f5 : L 0 3 ≤ 3 := (hbounds 0 3 (by decide)).2
  have f21 : L 1 4 ≤ 3 := (hbounds 1 4 (by decide)).2
  have f23 : L 1 5 ≤ 3 := (hbounds 1 5 (by decide)).2
  have f25 : L 1 6 ≤ 3 := (hbounds 1 6 (by decide)).2
  have f87 : L 6 1 ≤ 3 := (hbounds 6 1 (by decide)).2
  have f89 : L 6 2 ≤ 3 := (hbounds 6 2 (by decide)).2
  have f94 : 1 ≤ L 6 5 := (hbounds 6 5 (by decide)).1
  have f105 : L 7 3 ≤ 3 := (hbounds 7 3 (by decide)).2
  have f108 : 1 ≤ L 7 5 := (hbounds 7 5 (by decide)).1
  have f110 : 1 ≤ L 7 6 := (hbounds 7 6 (by decide)).1
  have f112 : 2 ≤ L 0 4 := bound_from_not_le b0
  have f114 : 3 ≤ L 1 3 := bound_from_not_le b2
  have f115 : L 1 4 ≤ L 1 3 := bound_compare f21 f114 (by decide)
  have f116 : L 0 4 < L 0 3 := bound_reverse (hO 0 1 3 4 (by decide) (by decide) (by decide)).1 f115
  have f117 : 3 ≤ L 0 3 := bound_lower f112 f116
  have f118 : L 0 4 ≤ 2 := bound_upper f5 f116
  have f119 : L 1 5 ≤ L 1 3 := bound_compare f23 f114 (by decide)
  have f120 : L 0 5 < L 0 3 := bound_reverse (hO 0 1 3 5 (by decide) (by decide) (by decide)).1 f119
  have f121 : L 0 5 ≤ 2 := bound_upper f5 f120
  have f122 : L 1 6 ≤ L 1 3 := bound_compare f25 f114 (by decide)
  have f123 : L 0 6 < L 0 3 := bound_reverse (hO 0 1 3 6 (by decide) (by decide) (by decide)).1 f122
  have f124 : L 0 6 ≤ 2 := bound_upper f5 f123
  have f136 : L 0 4 ≤ L 0 3 := bound_compare f118 f117 (by decide)
  have f137 : L 7 4 < L 7 3 := bound_forward (hO 0 3 4 7 (by decide) (by decide) (by decide)).2.1 f136
  have f139 : L 7 4 ≤ 2 := bound_upper f105 f137
  have f149 : L 0 5 ≤ L 0 4 := bound_compare f121 f112 (by decide)
  have f150 : L 6 5 < L 6 4 := bound_forward (hO 0 4 5 6 (by decide) (by decide) (by decide)).2.1 f149
  have f151 : 2 ≤ L 6 4 := bound_lower f94 f150
  have f153 : L 0 5 ≤ L 0 4 := bound_compare f121 f112 (by decide)
  have f154 : L 7 5 < L 7 4 := bound_forward (hO 0 4 5 7 (by decide) (by decide) (by decide)).2.1 f153
  have f156 : L 7 5 ≤ 1 := bound_upper f139 f154
  have f160 : L 7 5 ≤ L 7 6 := bound_compare f156 f110 (by decide)
  have f161 : L 0 5 < L 0 6 := bound_reverse (hO 0 5 6 7 (by decide) (by decide) (by decide)).2.1 f160
  have f163 : L 0 5 ≤ 1 := bound_upper f124 f161
  have f167 : L 1 4 ≤ L 1 3 := bound_compare f21 f114 (by decide)
  have f168 : L 6 4 < L 6 3 := bound_forward (hO 1 3 4 6 (by decide) (by decide) (by decide)).2.1 f167
  have f169 : 3 ≤ L 6 3 := bound_lower f151 f168
  have f183 : L 6 2 ≤ L 6 3 := bound_compare f89 f169 (by decide)
  have f184 : L 7 2 < L 7 3 := bound_reverse (hO 2 3 6 7 (by decide) (by decide) (by decide)).2.2.2 f183
  have f185 : L 7 2 ≤ 2 := bound_upper f105 f184
  have f213 : L 0 5 ≤ L 0 1 := bound_compare f163 f0 (by decide)
  have f214 : L 7 5 < L 7 1 := bound_forward (hO 0 1 5 7 (by decide) (by decide) (by decide)).2.1 f213
  have f215 : 2 ≤ L 7 1 := bound_lower f108 f214
  have f228 : L 0 5 ≤ L 0 2 := bound_compare f163 f2 (by decide)
  have f229 : L 7 5 < L 7 2 := bound_forward (hO 0 2 5 7 (by decide) (by decide) (by decide)).2.1 f228
  have f230 : 2 ≤ L 7 2 := bound_lower f108 f229
  have f262 : L 7 2 ≤ L 7 1 := bound_compare f185 f215 (by decide)
  have f263 : L 6 2 < L 6 1 := bound_forward (hO 1 2 6 7 (by decide) (by decide) (by decide)).2.2.2 f262
  have f265 : L 6 2 ≤ 2 := bound_upper f87 f263
  have f280 : L 7 4 ≤ L 7 2 := bound_compare f139 f230 (by decide)
  have f281 : L 6 4 < L 6 2 := bound_forward (hO 2 4 6 7 (by decide) (by decide) (by decide)).2.2.2 f280
  have f283 : L 6 4 ≤ 1 := bound_upper f265 f281
  exact bound_contradiction f151 f283 (by decide)

private theorem leaf_23 (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L)
    (b0 : ¬ L 0 4 ≤ 1)
    (b1 : ¬ L 1 2 ≤ 2)
    : False := by
  have f3 : L 0 2 ≤ 3 := (hbounds 0 2 (by decide)).2
  have f4 : 1 ≤ L 0 3 := (hbounds 0 3 (by decide)).1
  have f19 : L 1 3 ≤ 3 := (hbounds 1 3 (by decide)).2
  have f21 : L 1 4 ≤ 3 := (hbounds 1 4 (by decide)).2
  have f23 : L 1 5 ≤ 3 := (hbounds 1 5 (by decide)).2
  have f25 : L 1 6 ≤ 3 := (hbounds 1 6 (by decide)).2
  have f89 : L 6 2 ≤ 3 := (hbounds 6 2 (by decide)).2
  have f94 : 1 ≤ L 6 5 := (hbounds 6 5 (by decide)).1
  have f103 : L 7 2 ≤ 3 := (hbounds 7 2 (by decide)).2
  have f108 : 1 ≤ L 7 5 := (hbounds 7 5 (by decide)).1
  have f110 : 1 ≤ L 7 6 := (hbounds 7 6 (by decide)).1
  have f112 : 2 ≤ L 0 4 := bound_from_not_le b0
  have f113 : 3 ≤ L 1 2 := bound_from_not_le b1
  have f114 : L 1 3 ≤ L 1 2 := bound_compare f19 f113 (by decide)
  have f115 : L 0 3 < L 0 2 := bound_reverse (hO 0 1 2 3 (by decide) (by decide) (by decide)).1 f114
  have f117 : L 0 3 ≤ 2 := bound_upper f3 f115
  have f118 : L 1 4 ≤ L 1 2 := bound_compare f21 f113 (by decide)
  have f119 : L 0 4 < L 0 2 := bound_reverse (hO 0 1 2 4 (by decide) (by decide) (by decide)).1 f118
  have f120 : 3 ≤ L 0 2 := bound_lower f112 f119
  have f121 : L 0 4 ≤ 2 := bound_upper f3 f119
  have f122 : L 1 5 ≤ L 1 2 := bound_compare f23 f113 (by decide)
  have f123 : L 0 5 < L 0 2 := bound_reverse (hO 0 1 2 5 (by decide) (by decide) (by decide)).1 f122
  have f124 : L 0 5 ≤ 2 := bound_upper f3 f123
  have f125 : L 1 6 ≤ L 1 2 := bound_compare f25 f113 (by decide)
  have f126 : L 0 6 < L 0 2 := bound_reverse (hO 0 1 2 6 (by decide) (by decide) (by decide)).1 f125
  have f127 : L 0 6 ≤ 2 := bound_upper f3 f126
  have f147 : L 0 3 ≤ L 0 2 := bound_compare f117 f120 (by decide)
  have f148 : L 6 3 < L 6 2 := bound_forward (hO 0 2 3 6 (by decide) (by decide) (by decide)).2.1 f147
  have f150 : L 6 3 ≤ 2 := bound_upper f89 f148
  have f161 : L 0 4 ≤ L 0 2 := bound_compare f121 f120 (by decide)
  have f162 : L 7 4 < L 7 2 := bound_forward (hO 0 2 4 7 (by decide) (by decide) (by decide)).2.1 f161
  have f163 : L 7 4 ≤ 2 := bound_upper f103 f162
  have f173 : L 0 5 ≤ L 0 4 := bound_compare f124 f112 (by decide)
  have f174 : L 6 5 < L 6 4 := bound_forward (hO 0 4 5 6 (by decide) (by decide) (by decide)).2.1 f173
  have f175 : 2 ≤ L 6 4 := bound_lower f94 f174
  have f177 : L 0 5 ≤ L 0 4 := bound_compare f124 f112 (by decide)
  have f178 : L 7 5 < L 7 4 := bound_forward (hO 0 4 5 7 (by decide) (by decide) (by decide)).2.1 f177
  have f180 : L 7 5 ≤ 1 := bound_upper f163 f178
  have f184 : L 7 5 ≤ L 7 6 := bound_compare f180 f110 (by decide)
  have f185 : L 0 5 < L 0 6 := bound_reverse (hO 0 5 6 7 (by decide) (by decide) (by decide)).2.1 f184
  have f187 : L 0 5 ≤ 1 := bound_upper f127 f185
  have f211 : L 6 3 ≤ L 6 4 := bound_compare f150 f175 (by decide)
  have f212 : L 7 3 < L 7 4 := bound_reverse (hO 3 4 6 7 (by decide) (by decide) (by decide)).2.2.2 f211
  have f213 : L 7 3 ≤ 1 := bound_upper f163 f212
  have f269 : L 0 5 ≤ L 0 3 := bound_compare f187 f4 (by decide)
  have f270 : L 7 5 < L 7 3 := bound_forward (hO 0 3 5 7 (by decide) (by decide) (by decide)).2.1 f269
  have f272 : L 7 5 ≤ 0 := bound_upper f213 f270
  exact bound_contradiction f108 f272 (by decide)

theorem ordinal_crossing_unsat (L : Fin 8 → Fin 8 → Nat)
    (hbounds : ∀ v u : Fin 8, v ≠ u → 1 ≤ L v u ∧ L v u ≤ 3)
    (hO : OrdinalCrossing L) : False := by
  by_cases b0 : L 0 4 ≤ 1
  ·
    by_cases b1 : L 1 6 ≤ 2
    ·
      exact leaf_0 L hbounds hO b0 b1
    ·
      exact leaf_1 L hbounds hO b0 b1
  ·
    by_cases b1 : L 1 2 ≤ 2
    ·
      by_cases b2 : L 1 3 ≤ 2
      ·
        by_cases b3 : L 1 4 ≤ 1
        ·
          exact leaf_2 L hbounds hO b0 b1 b2 b3
        ·
          by_cases b4 : L 0 7 ≤ 2
          ·
            by_cases b5 : L 6 4 ≤ 1
            ·
              exact leaf_3 L hbounds hO b0 b1 b2 b3 b4 b5
            ·
              by_cases b6 : L 0 1 ≤ 2
              ·
                by_cases b7 : L 6 5 ≤ 2
                ·
                  by_cases b8 : L 7 4 ≤ 1
                  ·
                    exact leaf_4 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8
                  ·
                    by_cases b9 : L 7 5 ≤ 2
                    ·
                      by_cases b10 : L 7 6 ≤ 2
                      ·
                        by_cases b11 : L 0 2 ≤ 2
                        ·
                          by_cases b12 : L 0 6 ≤ 2
                          ·
                            by_cases b13 : L 2 6 ≤ 1
                            ·
                              by_cases b14 : L 0 3 ≤ 2
                              ·
                                exact leaf_5 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
                              ·
                                exact leaf_6 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
                            ·
                              by_cases b14 : L 1 0 ≤ 2
                              ·
                                by_cases b15 : L 1 6 ≤ 1
                                ·
                                  exact leaf_7 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                                ·
                                  by_cases b16 : L 0 5 ≤ 2
                                  ·
                                    by_cases b17 : L 0 3 ≤ 2
                                    ·
                                      by_cases b18 : L 0 6 ≤ 1
                                      ·
                                        exact leaf_8 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18
                                      ·
                                        by_cases b19 : L 0 3 ≤ 1
                                        ·
                                          exact leaf_9 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19
                                        ·
                                          exact leaf_10 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19
                                    ·
                                      exact leaf_11 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
                                  ·
                                    exact leaf_12 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16
                              ·
                                exact leaf_13 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
                          ·
                            exact leaf_14 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
                        ·
                          by_cases b12 : L 0 3 ≤ 1
                          ·
                            exact leaf_15 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
                          ·
                            exact leaf_16 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
                      ·
                        exact leaf_17 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                    ·
                      exact leaf_18 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                ·
                  exact leaf_19 L hbounds hO b0 b1 b2 b3 b4 b5 b6 b7
              ·
                exact leaf_20 L hbounds hO b0 b1 b2 b3 b4 b5 b6
          ·
            exact leaf_21 L hbounds hO b0 b1 b2 b3 b4
      ·
        exact leaf_22 L hbounds hO b0 b1 b2
    ·
      exact leaf_23 L hbounds hO b0 b1

theorem erdos982_n8_crossing_weights
    (d : Fin 8 → Fin 8 → ℝ)
    (hsym : ∀ i j, d i j = d j i)
    (hcross1 : ∀ i j k l : Fin 8, i < j → j < k → k < l →
      d i k + d j l > d i j + d k l)
    (hcross2 : ∀ i j k l : Fin 8, i < j → j < k → k < l →
      d i k + d j l > d i l + d j k) :
    ∃ i : Fin 8, 4 ≤ ((Finset.univ.erase i).image (fun j => d i j)).card := by
  by_contra hno
  have hall : ∀ i : Fin 8, ((Finset.univ.erase i).image (fun j => d i j)).card < 4 := by
    intro i
    exact lt_of_not_ge (fun hge => hno ⟨i, hge⟩)
  let S : Fin 8 → Finset ℝ := fun i => (Finset.univ.erase i).image (fun j => d i j)
  let L : Fin 8 → Fin 8 → Nat := fun i j => ((S i).filter (fun r => r < d i j)).card + 1
  have hmemS : ∀ i j : Fin 8, i ≠ j → d i j ∈ S i := by
    intro i j hij
    exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, rfl⟩
  have hbounds : ∀ i j : Fin 8, i ≠ j → 1 ≤ L i j ∧ L i j ≤ 3 := by
    intro i j hij
    refine ⟨by dsimp only [L]; omega, ?_⟩
    have hss : (S i).filter (fun r => r < d i j) ⊂ S i := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hm : d i j ∈ (S i).filter (fun r => r < d i j) := by rw [heq]; exact hmemS i j hij
      have hlt : d i j < d i j := (Finset.mem_filter.mp hm).2
      exact lt_irrefl _ hlt
    have hlt := Finset.card_lt_card hss
    have hcard : (S i).card < 4 := hall i
    dsimp only [L]
    omega
  have hlt_L : ∀ i u v : Fin 8, i ≠ u → i ≠ v → d i u < d i v → L i u < L i v := by
    intro i u v hu hv hduv
    have hss : (S i).filter (fun r => r < d i u) ⊂ (S i).filter (fun r => r < d i v) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hru⟩
        exact Finset.mem_filter.mpr ⟨hrS, lt_trans hru hduv⟩
      · intro heq
        have hm : d i u ∈ (S i).filter (fun r => r < d i v) :=
          Finset.mem_filter.mpr ⟨hmemS i u hu, hduv⟩
        rw [← heq] at hm
        exact lt_irrefl _ (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_lt_card hss
    dsimp only [L]
    omega
  have hle_of_L : ∀ i u v : Fin 8, i ≠ u → i ≠ v → L i u ≤ L i v → d i u ≤ d i v := by
    intro i u v hu hv hL
    by_contra hnot
    have hlt := hlt_L i v u hv hu (lt_of_not_ge hnot)
    omega
  have hO : OrdinalCrossing L := by
    intro i j k l hij hjk hkl
    have hc1 := hcross1 i j k l hij hjk hkl
    have hc2 := hcross2 i j k l hij hjk hkl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      have d1 := hle_of_L i k l (ne_of_lt (lt_trans hij hjk)) (ne_of_lt (lt_trans (lt_trans hij hjk) hkl)) h1
      have d2 := hle_of_L j l k (ne_of_lt (lt_trans hjk hkl)) (ne_of_lt hjk) h2
      linarith
    · rintro ⟨h1, h2⟩
      have d1 := hle_of_L i k j (ne_of_lt (lt_trans hij hjk)) (ne_of_lt hij) h1
      have d2 := hle_of_L l j k (ne_of_gt (lt_trans hjk hkl)) (ne_of_gt hkl) h2
      rw [hsym l j, hsym l k] at d2
      linarith
    · rintro ⟨h1, h2⟩
      have d1 := hle_of_L j l i (ne_of_lt (lt_trans hjk hkl)) (ne_of_gt hij) h1
      have d2 := hle_of_L k i l (ne_of_gt (lt_trans hij hjk)) (ne_of_lt hkl) h2
      rw [hsym j i] at d1
      rw [hsym k i] at d2
      linarith
    · rintro ⟨h1, h2⟩
      have d1 := hle_of_L l j i (ne_of_gt (lt_trans hjk hkl)) (ne_of_gt (lt_trans (lt_trans hij hjk) hkl)) h1
      have d2 := hle_of_L k i j (ne_of_gt (lt_trans hij hjk)) (ne_of_gt hjk) h2
      rw [hsym l j, hsym l i] at d1
      rw [hsym k i, hsym k j] at d2
      linarith
  exact ordinal_crossing_unsat L hbounds hO

/-! ## Part 6: Euclidean Geometry in ℝ × ℝ and Strictly Convex Octagon Theorem -/

noncomputable def euclidDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

def orient2 (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def StrictlyConvexCyclic (P : Fin 8 → ℝ × ℝ) : Prop :=
  ∀ i j k : Fin 8, i < j → j < k → 0 < orient2 (P i) (P j) (P k)

lemma euclidDist_symm (p q : ℝ × ℝ) : euclidDist p q = euclidDist q p := by
  unfold euclidDist
  congr 1
  ring

lemma euclidDist_between (A C O : ℝ × ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hO1 : O.1 = (1 - t) * A.1 + t * C.1)
    (hO2 : O.2 = (1 - t) * A.2 + t * C.2) :
    euclidDist A O + euclidDist O C = euclidDist A C := by
  unfold euclidDist
  have h1 : (A.1 - O.1) ^ 2 + (A.2 - O.2) ^ 2 = t ^ 2 * ((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2) := by
    rw [hO1, hO2]; ring
  have h2 : (O.1 - C.1) ^ 2 + (O.2 - C.2) ^ 2 = (1 - t) ^ 2 * ((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2) := by
    rw [hO1, hO2]; ring
  rw [h1, h2, Real.sqrt_mul (sq_nonneg t), Real.sqrt_mul (sq_nonneg (1 - t)),
      Real.sqrt_sq ht0, Real.sqrt_sq (by linarith)]
  ring

lemma euclidDist_strict_triangle (X Y Z : ℝ × ℝ) (hne : orient2 X Y Z ≠ 0) :
    euclidDist X Z < euclidDist X Y + euclidDist Y Z := by
  unfold euclidDist
  set u1 := Y.1 - X.1
  set u2 := Y.2 - X.2
  set v1 := Z.1 - Y.1
  set v2 := Z.2 - Y.2
  have hXY : (X.1 - Y.1) ^ 2 + (X.2 - Y.2) ^ 2 = u1 ^ 2 + u2 ^ 2 := by dsimp [u1, u2]; ring
  have hYZ : (Y.1 - Z.1) ^ 2 + (Y.2 - Z.2) ^ 2 = v1 ^ 2 + v2 ^ 2 := by dsimp [v1, v2]; ring
  have hXZ : (X.1 - Z.1) ^ 2 + (X.2 - Z.2) ^ 2 = (u1 + v1) ^ 2 + (u2 + v2) ^ 2 := by
    dsimp [u1, u2, v1, v2]; ring
  have hdet : u1 * v2 - u2 * v1 ≠ 0 := by
    have heq : u1 * v2 - u2 * v1 = orient2 X Y Z := by dsimp [u1, u2, v1, v2, orient2]; ring
    rw [heq]; exact hne
  rw [hXY, hYZ, hXZ]
  have hu_nn : 0 ≤ u1 ^ 2 + u2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hv_nn : 0 ≤ v1 ^ 2 + v2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have huv_nn : 0 ≤ (u1 + v1) ^ 2 + (u2 + v2) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hlag : (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) - (u1 * v1 + u2 * v2) ^ 2 =
      (u1 * v2 - u2 * v1) ^ 2 := by ring
  have hpos_det : 0 < (u1 * v2 - u2 * v1) ^ 2 := sq_pos_of_ne_zero hdet
  have hcs : u1 * v1 + u2 * v2 < Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.sqrt (v1 ^ 2 + v2 ^ 2) := by
    have hprod_nonneg : 0 ≤ Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.sqrt (v1 ^ 2 + v2 ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    by_cases hneg : u1 * v1 + u2 * v2 < 0
    · linarith
    · have hge : 0 ≤ u1 * v1 + u2 * v2 := le_of_not_gt hneg
      have hsq : (u1 * v1 + u2 * v2) ^ 2 < (Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.sqrt (v1 ^ 2 + v2 ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
        linarith
      nlinarith
  have hsq_lt : (Real.sqrt ((u1 + v1) ^ 2 + (u2 + v2) ^ 2)) ^ 2 <
      (Real.sqrt (u1 ^ 2 + u2 ^ 2) + Real.sqrt (v1 ^ 2 + v2 ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt huv_nn]
    have h1 := Real.sq_sqrt hu_nn
    have h2 := Real.sq_sqrt hv_nn
    nlinarith
  have hnn1 : 0 ≤ Real.sqrt ((u1 + v1) ^ 2 + (u2 + v2) ^ 2) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ Real.sqrt (u1 ^ 2 + u2 ^ 2) + Real.sqrt (v1 ^ 2 + v2 ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

lemma crossing_sum_ineqs_of_quad (A B C D : ℝ × ℝ)
    (h1 : 0 < orient2 A B D) (h2 : 0 < orient2 B C D)
    (h3 : 0 < orient2 A B C) (h4 : 0 < orient2 A C D) :
    euclidDist A C + euclidDist B D > euclidDist A B + euclidDist C D ∧
    euclidDist A C + euclidDist B D > euclidDist A D + euclidDist B C := by
  set d1 := orient2 A B D
  set d2 := orient2 B C D
  set d3 := orient2 A B C
  set d4 := orient2 A C D
  have hsum : d1 + d2 = d3 + d4 := by dsimp [d1, d2, d3, d4, orient2]; ring
  set S := d1 + d2
  have hS : 0 < S := by linarith
  set t := d1 / S
  set s := d3 / S
  have ht0 : 0 < t := div_pos h1 hS
  have ht1 : t < 1 := by rw [div_lt_one hS]; linarith
  have hs0 : 0 < s := div_pos h3 hS
  have hs1 : s < 1 := by rw [div_lt_one hS]; linarith
  let O : ℝ × ℝ := ((1 - t) * A.1 + t * C.1, (1 - t) * A.2 + t * C.2)
  have hO_BD1 : O.1 = (1 - s) * B.1 + s * D.1 := by
    have hpoly : d2 * A.1 + d1 * C.1 = d4 * B.1 + d3 * D.1 := by
      dsimp [d1, d2, d3, d4, orient2]; ring
    dsimp only [O, t, s]
    have hS0 : S ≠ 0 := ne_of_gt hS
    field_simp [hS0]
    have hS1 : S - d1 = d2 := by dsimp [S]; ring
    have hS2 : S - d3 = d4 := by dsimp [S]; linarith
    rw [hS1, hS2]
    exact hpoly
  have hO_BD2 : O.2 = (1 - s) * B.2 + s * D.2 := by
    have hpoly : d2 * A.2 + d1 * C.2 = d4 * B.2 + d3 * D.2 := by
      dsimp [d1, d2, d3, d4, orient2]; ring
    dsimp only [O, t, s]
    have hS0 : S ≠ 0 := ne_of_gt hS
    field_simp [hS0]
    have hS1 : S - d1 = d2 := by dsimp [S]; ring
    have hS2 : S - d3 = d4 := by dsimp [S]; linarith
    rw [hS1, hS2]
    exact hpoly
  have hAC : euclidDist A O + euclidDist O C = euclidDist A C :=
    euclidDist_between A C O t (le_of_lt ht0) (le_of_lt ht1) rfl rfl
  have hBD : euclidDist B O + euclidDist O D = euclidDist B D :=
    euclidDist_between B D O s (le_of_lt hs0) (le_of_lt hs1) hO_BD1 hO_BD2
  have ho_AOB : orient2 A O B ≠ 0 := by
    have heq : orient2 A O B = -t * d3 := by dsimp [O, orient2, d3]; ring
    rw [heq]; exact ne_of_lt (by nlinarith)
  have ho_COD : orient2 C O D ≠ 0 := by
    have heq : orient2 C O D = -(1 - t) * d4 := by dsimp [O, orient2, d4]; ring
    rw [heq]; exact ne_of_lt (by nlinarith)
  have ho_AOD : orient2 A O D ≠ 0 := by
    have heq : orient2 A O D = t * d4 := by dsimp [O, orient2, d4]; ring
    rw [heq]; exact ne_of_gt (by nlinarith)
  have ho_BOC : orient2 B O C ≠ 0 := by
    have heq : orient2 B O C = -s * d2 := by
      rw [show O = ((1 - s) * B.1 + s * D.1, (1 - s) * B.2 + s * D.2) from Prod.ext hO_BD1 hO_BD2]
      dsimp [orient2, d2]; ring
    rw [heq]; exact ne_of_lt (by nlinarith)
  have tAB := euclidDist_strict_triangle A O B ho_AOB
  have tCD := euclidDist_strict_triangle C O D ho_COD
  have tAD := euclidDist_strict_triangle A O D ho_AOD
  have tBC := euclidDist_strict_triangle B O C ho_BOC
  rw [euclidDist_symm O B] at tAB
  rw [euclidDist_symm C O] at tCD
  constructor <;> linarith

theorem erdos982_n8_strictly_convex_octagon
    (P : Fin 8 → ℝ × ℝ) (hconv : StrictlyConvexCyclic P) :
    ∃ i : Fin 8, 4 ≤ ((Finset.univ.erase i).image (fun j => euclidDist (P i) (P j))).card := by
  apply erdos982_n8_crossing_weights (fun i j => euclidDist (P i) (P j))
  · intro i j; exact euclidDist_symm (P i) (P j)
  · intro i j k l hij hjk hkl
    exact (crossing_sum_ineqs_of_quad (P i) (P j) (P k) (P l)
      (hconv i j l hij (lt_trans hjk hkl))
      (hconv j k l hjk hkl)
      (hconv i j k hij hjk)
      (hconv i k l (lt_trans hij hjk) hkl)).1
  · intro i j k l hij hjk hkl
    exact (crossing_sum_ineqs_of_quad (P i) (P j) (P k) (P l)
      (hconv i j l hij (lt_trans hjk hkl))
      (hconv j k l hjk hkl)
      (hconv i j k hij hjk)
      (hconv i k l (lt_trans hij hjk) hkl)).2

theorem erdos982_n8_main :
    (∀ P : Fin 8 → ℝ × ℝ, StrictlyConvexCyclic P →
      ∃ i : Fin 8, 4 ≤ ((Finset.univ.erase i).image (fun j => euclidDist (P i) (P j))).card) ∧
    (∀ d : Fin 8 → Fin 8 → ℝ,
      (∀ i j, d i j = d j i) →
      (∀ i j k l : Fin 8, i < j → j < k → k < l → d i k + d j l > d i j + d k l) →
      (∀ i j k l : Fin 8, i < j → j < k → k < l → d i k + d j l > d i l + d j k) →
      ∃ i : Fin 8, 4 ≤ ((Finset.univ.erase i).image (fun j => d i j)).card) :=
  ⟨erdos982_n8_strictly_convex_octagon, erdos982_n8_crossing_weights⟩

end Erdos982N8