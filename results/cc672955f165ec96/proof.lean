import Std

namespace D10NaturalDeduction

abbrev Rank := Fin 10 → Fin 10 → Fin 4
def B (r : Rank) (i j : Fin 10) (k : Nat) : Prop := k ≤ (r i j).val
def G (r : Rank) (i j k : Fin 10) : Prop := (r i j).val ≤ (r i k).val
def off (i j : Fin 10) : Nat := (j.val+10-i.val)%10

structure Local where
  r : Rank
  a : ∀ i j k l : Fin 10, i<j → j<k → k<l → G r i k j → G r l j k → False
  b : ∀ i j k l : Fin 10, i<j → j<k → k<l → G r j l i → G r k i l → False
  c : ∀ i j k l : Fin 10, i<j → j<k → k<l → G r i k l → G r j l k → False
  d : ∀ i j k l : Fin 10, i<j → j<k → k<l → G r l j i → G r k i j → False
  e : ∀ i a b c d : Fin 10, 0<off i a → off i a<off i b → off i b<off i c → off i c<off i d →
    G r a i b → G r b i a → G r b i c → G r c i b → G r c i d → G r d i c → False

private theorem m (s : Local) (i j : Fin 10) (k : Nat) :
    B s.r i j (k+1) → ¬ B s.r i j k → False := by
  simp only [B]
  omega

private theorem g0 (s : Local) (i j k : Fin 10) :
    ¬ G s.r i j k → ¬ B s.r i j 1 → False := by
  simp only [G,B]
  omega

private theorem gm (s : Local) (i j k : Fin 10) (t : Nat) :
    ¬ G s.r i j k → ¬ B s.r i j (t+1) → B s.r i k t → False := by
  simp only [G,B]
  omega

private theorem g3 (s : Local) (i j k : Fin 10) :
    ¬ G s.r i j k → B s.r i k 3 → False := by
  have hh := (s.r i j).isLt
  simp only [G,B]
  omega

private theorem C {p : Prop} (h : ¬ p → False) : p := Classical.byContradiction h

private abbrev p3 (s : Local) := B s.r 0 1 1
private abbrev p6 (s : Local) := B s.r 0 2 1
private abbrev p7 (s : Local) := B s.r 0 2 2
private abbrev p8 (s : Local) := B s.r 0 2 3
private abbrev p9 (s : Local) := B s.r 0 3 1
private abbrev p10 (s : Local) := B s.r 0 3 2
private abbrev p11 (s : Local) := B s.r 0 3 3
private abbrev p12 (s : Local) := B s.r 0 4 1
private abbrev p13 (s : Local) := B s.r 0 4 2
private abbrev p14 (s : Local) := B s.r 0 4 3
private abbrev p15 (s : Local) := B s.r 0 5 1
private abbrev p16 (s : Local) := B s.r 0 5 2
private abbrev p17 (s : Local) := B s.r 0 5 3
private abbrev p18 (s : Local) := B s.r 0 6 1
private abbrev p19 (s : Local) := B s.r 0 6 2
private abbrev p20 (s : Local) := B s.r 0 6 3
private abbrev p21 (s : Local) := B s.r 0 7 1
private abbrev p22 (s : Local) := B s.r 0 7 2
private abbrev p23 (s : Local) := B s.r 0 7 3
private abbrev p24 (s : Local) := B s.r 0 8 1
private abbrev p25 (s : Local) := B s.r 0 8 2
private abbrev p26 (s : Local) := B s.r 0 8 3
private abbrev p32 (s : Local) := B s.r 1 0 3
private abbrev p36 (s : Local) := B s.r 1 2 1
private abbrev p39 (s : Local) := B s.r 1 3 1
private abbrev p40 (s : Local) := B s.r 1 3 2
private abbrev p42 (s : Local) := B s.r 1 4 1
private abbrev p43 (s : Local) := B s.r 1 4 2
private abbrev p44 (s : Local) := B s.r 1 4 3
private abbrev p45 (s : Local) := B s.r 1 5 1
private abbrev p46 (s : Local) := B s.r 1 5 2
private abbrev p47 (s : Local) := B s.r 1 5 3
private abbrev p48 (s : Local) := B s.r 1 6 1
private abbrev p49 (s : Local) := B s.r 1 6 2
private abbrev p50 (s : Local) := B s.r 1 6 3
private abbrev p51 (s : Local) := B s.r 1 7 1
private abbrev p52 (s : Local) := B s.r 1 7 2
private abbrev p53 (s : Local) := B s.r 1 7 3
private abbrev p54 (s : Local) := B s.r 1 8 1
private abbrev p55 (s : Local) := B s.r 1 8 2
private abbrev p56 (s : Local) := B s.r 1 8 3
private abbrev p57 (s : Local) := B s.r 1 9 1
private abbrev p58 (s : Local) := B s.r 1 9 2
private abbrev p59 (s : Local) := B s.r 1 9 3
private abbrev p60 (s : Local) := B s.r 2 0 1
private abbrev p65 (s : Local) := B s.r 2 1 3
private abbrev p69 (s : Local) := B s.r 2 3 1
private abbrev p72 (s : Local) := B s.r 2 4 1
private abbrev p73 (s : Local) := B s.r 2 4 2
private abbrev p75 (s : Local) := B s.r 2 5 1
private abbrev p76 (s : Local) := B s.r 2 5 2
private abbrev p77 (s : Local) := B s.r 2 5 3
private abbrev p78 (s : Local) := B s.r 2 6 1
private abbrev p79 (s : Local) := B s.r 2 6 2
private abbrev p80 (s : Local) := B s.r 2 6 3
private abbrev p82 (s : Local) := B s.r 2 7 2
private abbrev p83 (s : Local) := B s.r 2 7 3
private abbrev p84 (s : Local) := B s.r 2 8 1
private abbrev p85 (s : Local) := B s.r 2 8 2
private abbrev p86 (s : Local) := B s.r 2 8 3
private abbrev p87 (s : Local) := B s.r 2 9 1
private abbrev p88 (s : Local) := B s.r 2 9 2
private abbrev p92 (s : Local) := B s.r 3 0 3
private abbrev p93 (s : Local) := B s.r 3 1 1
private abbrev p98 (s : Local) := B s.r 3 2 3
private abbrev p103 (s : Local) := B s.r 3 4 2
private abbrev p105 (s : Local) := B s.r 3 5 1
private abbrev p107 (s : Local) := B s.r 3 5 3
private abbrev p108 (s : Local) := B s.r 3 6 1
private abbrev p109 (s : Local) := B s.r 3 6 2
private abbrev p111 (s : Local) := B s.r 3 7 1
private abbrev p112 (s : Local) := B s.r 3 7 2
private abbrev p113 (s : Local) := B s.r 3 7 3
private abbrev p115 (s : Local) := B s.r 3 8 2
private abbrev p120 (s : Local) := B s.r 4 0 1
private abbrev p121 (s : Local) := B s.r 4 0 2
private abbrev p123 (s : Local) := B s.r 4 1 1
private abbrev p124 (s : Local) := B s.r 4 1 2
private abbrev p125 (s : Local) := B s.r 4 1 3
private abbrev p126 (s : Local) := B s.r 4 2 1
private abbrev p128 (s : Local) := B s.r 4 2 3
private abbrev p130 (s : Local) := B s.r 4 3 2
private abbrev p131 (s : Local) := B s.r 4 3 3
private abbrev p136 (s : Local) := B s.r 4 5 2
private abbrev p137 (s : Local) := B s.r 4 5 3
private abbrev p138 (s : Local) := B s.r 4 6 1
private abbrev p140 (s : Local) := B s.r 4 6 3
private abbrev p141 (s : Local) := B s.r 4 7 1
private abbrev p142 (s : Local) := B s.r 4 7 2
private abbrev p143 (s : Local) := B s.r 4 7 3
private abbrev p144 (s : Local) := B s.r 4 8 1
private abbrev p145 (s : Local) := B s.r 4 8 2
private abbrev p146 (s : Local) := B s.r 4 8 3
private abbrev p148 (s : Local) := B s.r 4 9 2
private abbrev p155 (s : Local) := B s.r 5 1 3
private abbrev p157 (s : Local) := B s.r 5 2 2
private abbrev p159 (s : Local) := B s.r 5 3 1
private abbrev p161 (s : Local) := B s.r 5 3 3
private abbrev p163 (s : Local) := B s.r 5 4 2
private abbrev p174 (s : Local) := B s.r 5 8 1
private abbrev p177 (s : Local) := B s.r 5 9 1
private abbrev p180 (s : Local) := B s.r 6 0 1
private abbrev p182 (s : Local) := B s.r 6 0 3
private abbrev p183 (s : Local) := B s.r 6 1 1
private abbrev p184 (s : Local) := B s.r 6 1 2
private abbrev p185 (s : Local) := B s.r 6 1 3
private abbrev p187 (s : Local) := B s.r 6 2 2
private abbrev p188 (s : Local) := B s.r 6 2 3
private abbrev p189 (s : Local) := B s.r 6 3 1
private abbrev p190 (s : Local) := B s.r 6 3 2
private abbrev p191 (s : Local) := B s.r 6 3 3
private abbrev p192 (s : Local) := B s.r 6 4 1
private abbrev p193 (s : Local) := B s.r 6 4 2
private abbrev p194 (s : Local) := B s.r 6 4 3
private abbrev p195 (s : Local) := B s.r 6 5 1
private abbrev p196 (s : Local) := B s.r 6 5 2
private abbrev p203 (s : Local) := B s.r 6 7 3
private abbrev p204 (s : Local) := B s.r 6 8 1
private abbrev p205 (s : Local) := B s.r 6 8 2
private abbrev p207 (s : Local) := B s.r 6 9 1
private abbrev p208 (s : Local) := B s.r 6 9 2
private abbrev p209 (s : Local) := B s.r 6 9 3
private abbrev p210 (s : Local) := B s.r 7 0 1
private abbrev p211 (s : Local) := B s.r 7 0 2
private abbrev p212 (s : Local) := B s.r 7 0 3
private abbrev p214 (s : Local) := B s.r 7 1 2
private abbrev p215 (s : Local) := B s.r 7 1 3
private abbrev p217 (s : Local) := B s.r 7 2 2
private abbrev p218 (s : Local) := B s.r 7 2 3
private abbrev p219 (s : Local) := B s.r 7 3 1
private abbrev p220 (s : Local) := B s.r 7 3 2
private abbrev p221 (s : Local) := B s.r 7 3 3
private abbrev p222 (s : Local) := B s.r 7 4 1
private abbrev p223 (s : Local) := B s.r 7 4 2
private abbrev p224 (s : Local) := B s.r 7 4 3
private abbrev p225 (s : Local) := B s.r 7 5 1
private abbrev p226 (s : Local) := B s.r 7 5 2
private abbrev p228 (s : Local) := B s.r 7 6 1
private abbrev p237 (s : Local) := B s.r 7 9 1
private abbrev p238 (s : Local) := B s.r 7 9 2
private abbrev p239 (s : Local) := B s.r 7 9 3
private abbrev p240 (s : Local) := B s.r 8 0 1
private abbrev p241 (s : Local) := B s.r 8 0 2
private abbrev p243 (s : Local) := B s.r 8 1 1
private abbrev p244 (s : Local) := B s.r 8 1 2
private abbrev p245 (s : Local) := B s.r 8 1 3
private abbrev p246 (s : Local) := B s.r 8 2 1
private abbrev p247 (s : Local) := B s.r 8 2 2
private abbrev p248 (s : Local) := B s.r 8 2 3
private abbrev p249 (s : Local) := B s.r 8 3 1
private abbrev p250 (s : Local) := B s.r 8 3 2
private abbrev p251 (s : Local) := B s.r 8 3 3
private abbrev p252 (s : Local) := B s.r 8 4 1
private abbrev p253 (s : Local) := B s.r 8 4 2
private abbrev p254 (s : Local) := B s.r 8 4 3
private abbrev p255 (s : Local) := B s.r 8 5 1
private abbrev p256 (s : Local) := B s.r 8 5 2
private abbrev p257 (s : Local) := B s.r 8 5 3
private abbrev p258 (s : Local) := B s.r 8 6 1
private abbrev p259 (s : Local) := B s.r 8 6 2
private abbrev p260 (s : Local) := B s.r 8 6 3
private abbrev p261 (s : Local) := B s.r 8 7 1
private abbrev p270 (s : Local) := B s.r 9 0 1
private abbrev p273 (s : Local) := B s.r 9 1 1
private abbrev p274 (s : Local) := B s.r 9 1 2
private abbrev p275 (s : Local) := B s.r 9 1 3
private abbrev p276 (s : Local) := B s.r 9 2 1
private abbrev p277 (s : Local) := B s.r 9 2 2
private abbrev p278 (s : Local) := B s.r 9 2 3
private abbrev p279 (s : Local) := B s.r 9 3 1
private abbrev p280 (s : Local) := B s.r 9 3 2
private abbrev p281 (s : Local) := B s.r 9 3 3
private abbrev p282 (s : Local) := B s.r 9 4 1
private abbrev p283 (s : Local) := B s.r 9 4 2
private abbrev p284 (s : Local) := B s.r 9 4 3
private abbrev p285 (s : Local) := B s.r 9 5 1
private abbrev p286 (s : Local) := B s.r 9 5 2
private abbrev p287 (s : Local) := B s.r 9 5 3
private abbrev p288 (s : Local) := B s.r 9 6 1
private abbrev p289 (s : Local) := B s.r 9 6 2
private abbrev p290 (s : Local) := B s.r 9 6 3
private abbrev p291 (s : Local) := B s.r 9 7 1
private abbrev p292 (s : Local) := B s.r 9 7 2
private abbrev p293 (s : Local) := B s.r 9 7 3
private abbrev p294 (s : Local) := B s.r 9 8 1
private abbrev p319 (s : Local) := G s.r 0 1 9
private abbrev p321 (s : Local) := G s.r 0 2 1
private abbrev p323 (s : Local) := G s.r 0 2 3
private abbrev p326 (s : Local) := G s.r 0 2 6
private abbrev p327 (s : Local) := G s.r 0 2 7
private abbrev p328 (s : Local) := G s.r 0 2 8
private abbrev p329 (s : Local) := G s.r 0 2 9
private abbrev p331 (s : Local) := G s.r 0 3 1
private abbrev p332 (s : Local) := G s.r 0 3 2
private abbrev p334 (s : Local) := G s.r 0 3 4
private abbrev p335 (s : Local) := G s.r 0 3 5
private abbrev p336 (s : Local) := G s.r 0 3 6
private abbrev p337 (s : Local) := G s.r 0 3 7
private abbrev p338 (s : Local) := G s.r 0 3 8
private abbrev p339 (s : Local) := G s.r 0 3 9
private abbrev p341 (s : Local) := G s.r 0 4 1
private abbrev p342 (s : Local) := G s.r 0 4 2
private abbrev p343 (s : Local) := G s.r 0 4 3
private abbrev p345 (s : Local) := G s.r 0 4 5
private abbrev p346 (s : Local) := G s.r 0 4 6
private abbrev p347 (s : Local) := G s.r 0 4 7
private abbrev p348 (s : Local) := G s.r 0 4 8
private abbrev p349 (s : Local) := G s.r 0 4 9
private abbrev p351 (s : Local) := G s.r 0 5 1
private abbrev p352 (s : Local) := G s.r 0 5 2
private abbrev p353 (s : Local) := G s.r 0 5 3
private abbrev p354 (s : Local) := G s.r 0 5 4
private abbrev p356 (s : Local) := G s.r 0 5 6
private abbrev p357 (s : Local) := G s.r 0 5 7
private abbrev p358 (s : Local) := G s.r 0 5 8
private abbrev p359 (s : Local) := G s.r 0 5 9
private abbrev p362 (s : Local) := G s.r 0 6 2
private abbrev p363 (s : Local) := G s.r 0 6 3
private abbrev p364 (s : Local) := G s.r 0 6 4
private abbrev p365 (s : Local) := G s.r 0 6 5
private abbrev p367 (s : Local) := G s.r 0 6 7
private abbrev p368 (s : Local) := G s.r 0 6 8
private abbrev p371 (s : Local) := G s.r 0 7 1
private abbrev p372 (s : Local) := G s.r 0 7 2
private abbrev p373 (s : Local) := G s.r 0 7 3
private abbrev p375 (s : Local) := G s.r 0 7 5
private abbrev p376 (s : Local) := G s.r 0 7 6
private abbrev p378 (s : Local) := G s.r 0 7 8
private abbrev p379 (s : Local) := G s.r 0 7 9
private abbrev p381 (s : Local) := G s.r 0 8 1
private abbrev p382 (s : Local) := G s.r 0 8 2
private abbrev p383 (s : Local) := G s.r 0 8 3
private abbrev p385 (s : Local) := G s.r 0 8 5
private abbrev p386 (s : Local) := G s.r 0 8 6
private abbrev p387 (s : Local) := G s.r 0 8 7
private abbrev p389 (s : Local) := G s.r 0 8 9
private abbrev p406 (s : Local) := G s.r 1 0 6
private abbrev p420 (s : Local) := G s.r 1 2 0
private abbrev p429 (s : Local) := G s.r 1 2 9
private abbrev p430 (s : Local) := G s.r 1 3 0
private abbrev p432 (s : Local) := G s.r 1 3 2
private abbrev p434 (s : Local) := G s.r 1 3 4
private abbrev p435 (s : Local) := G s.r 1 3 5
private abbrev p437 (s : Local) := G s.r 1 3 7
private abbrev p439 (s : Local) := G s.r 1 3 9
private abbrev p440 (s : Local) := G s.r 1 4 0
private abbrev p442 (s : Local) := G s.r 1 4 2
private abbrev p443 (s : Local) := G s.r 1 4 3
private abbrev p445 (s : Local) := G s.r 1 4 5
private abbrev p446 (s : Local) := G s.r 1 4 6
private abbrev p448 (s : Local) := G s.r 1 4 8
private abbrev p449 (s : Local) := G s.r 1 4 9
private abbrev p452 (s : Local) := G s.r 1 5 2
private abbrev p453 (s : Local) := G s.r 1 5 3
private abbrev p454 (s : Local) := G s.r 1 5 4
private abbrev p456 (s : Local) := G s.r 1 5 6
private abbrev p457 (s : Local) := G s.r 1 5 7
private abbrev p458 (s : Local) := G s.r 1 5 8
private abbrev p459 (s : Local) := G s.r 1 5 9
private abbrev p462 (s : Local) := G s.r 1 6 2
private abbrev p463 (s : Local) := G s.r 1 6 3
private abbrev p464 (s : Local) := G s.r 1 6 4
private abbrev p465 (s : Local) := G s.r 1 6 5
private abbrev p467 (s : Local) := G s.r 1 6 7
private abbrev p468 (s : Local) := G s.r 1 6 8
private abbrev p473 (s : Local) := G s.r 1 7 3
private abbrev p474 (s : Local) := G s.r 1 7 4
private abbrev p475 (s : Local) := G s.r 1 7 5
private abbrev p476 (s : Local) := G s.r 1 7 6
private abbrev p478 (s : Local) := G s.r 1 7 8
private abbrev p479 (s : Local) := G s.r 1 7 9
private abbrev p480 (s : Local) := G s.r 1 8 0
private abbrev p482 (s : Local) := G s.r 1 8 2
private abbrev p483 (s : Local) := G s.r 1 8 3
private abbrev p484 (s : Local) := G s.r 1 8 4
private abbrev p485 (s : Local) := G s.r 1 8 5
private abbrev p486 (s : Local) := G s.r 1 8 6
private abbrev p487 (s : Local) := G s.r 1 8 7
private abbrev p489 (s : Local) := G s.r 1 8 9
private abbrev p490 (s : Local) := G s.r 1 9 0
private abbrev p492 (s : Local) := G s.r 1 9 2
private abbrev p493 (s : Local) := G s.r 1 9 3
private abbrev p494 (s : Local) := G s.r 1 9 4
private abbrev p497 (s : Local) := G s.r 1 9 7
private abbrev p498 (s : Local) := G s.r 1 9 8
private abbrev p501 (s : Local) := G s.r 2 0 1
private abbrev p503 (s : Local) := G s.r 2 0 3
private abbrev p509 (s : Local) := G s.r 2 0 9
private abbrev p517 (s : Local) := G s.r 2 1 7
private abbrev p518 (s : Local) := G s.r 2 1 8
private abbrev p530 (s : Local) := G s.r 2 3 0
private abbrev p531 (s : Local) := G s.r 2 3 1
private abbrev p541 (s : Local) := G s.r 2 4 1
private abbrev p543 (s : Local) := G s.r 2 4 3
private abbrev p545 (s : Local) := G s.r 2 4 5
private abbrev p550 (s : Local) := G s.r 2 5 0
private abbrev p553 (s : Local) := G s.r 2 5 3
private abbrev p554 (s : Local) := G s.r 2 5 4
private abbrev p556 (s : Local) := G s.r 2 5 6
private abbrev p557 (s : Local) := G s.r 2 5 7
private abbrev p558 (s : Local) := G s.r 2 5 8
private abbrev p559 (s : Local) := G s.r 2 5 9
private abbrev p564 (s : Local) := G s.r 2 6 4
private abbrev p565 (s : Local) := G s.r 2 6 5
private abbrev p567 (s : Local) := G s.r 2 6 7
private abbrev p568 (s : Local) := G s.r 2 6 8
private abbrev p575 (s : Local) := G s.r 2 7 5
private abbrev p576 (s : Local) := G s.r 2 7 6
private abbrev p578 (s : Local) := G s.r 2 7 8
private abbrev p581 (s : Local) := G s.r 2 8 1
private abbrev p585 (s : Local) := G s.r 2 8 5
private abbrev p586 (s : Local) := G s.r 2 8 6
private abbrev p587 (s : Local) := G s.r 2 8 7
private abbrev p589 (s : Local) := G s.r 2 8 9
private abbrev p591 (s : Local) := G s.r 2 9 1
private abbrev p593 (s : Local) := G s.r 2 9 3
private abbrev p594 (s : Local) := G s.r 2 9 4
private abbrev p595 (s : Local) := G s.r 2 9 5
private abbrev p598 (s : Local) := G s.r 2 9 8
private abbrev p608 (s : Local) := G s.r 3 0 8
private abbrev p612 (s : Local) := G s.r 3 1 2
private abbrev p614 (s : Local) := G s.r 3 1 4
private abbrev p626 (s : Local) := G s.r 3 2 6
private abbrev p627 (s : Local) := G s.r 3 2 7
private abbrev p641 (s : Local) := G s.r 3 4 1
private abbrev p650 (s : Local) := G s.r 3 5 0
private abbrev p651 (s : Local) := G s.r 3 5 1
private abbrev p652 (s : Local) := G s.r 3 5 2
private abbrev p654 (s : Local) := G s.r 3 5 4
private abbrev p658 (s : Local) := G s.r 3 5 8
private abbrev p665 (s : Local) := G s.r 3 6 5
private abbrev p667 (s : Local) := G s.r 3 6 7
private abbrev p675 (s : Local) := G s.r 3 7 5
private abbrev p676 (s : Local) := G s.r 3 7 6
private abbrev p678 (s : Local) := G s.r 3 7 8
private abbrev p685 (s : Local) := G s.r 3 8 5
private abbrev p687 (s : Local) := G s.r 3 8 7
private abbrev p690 (s : Local) := G s.r 3 9 0
private abbrev p701 (s : Local) := G s.r 4 0 1
private abbrev p703 (s : Local) := G s.r 4 0 3
private abbrev p705 (s : Local) := G s.r 4 0 5
private abbrev p712 (s : Local) := G s.r 4 1 2
private abbrev p713 (s : Local) := G s.r 4 1 3
private abbrev p715 (s : Local) := G s.r 4 1 5
private abbrev p718 (s : Local) := G s.r 4 1 8
private abbrev p723 (s : Local) := G s.r 4 2 3
private abbrev p725 (s : Local) := G s.r 4 2 5
private abbrev p727 (s : Local) := G s.r 4 2 7
private abbrev p736 (s : Local) := G s.r 4 3 6
private abbrev p737 (s : Local) := G s.r 4 3 7
private abbrev p738 (s : Local) := G s.r 4 3 8
private abbrev p750 (s : Local) := G s.r 4 5 0
private abbrev p751 (s : Local) := G s.r 4 5 1
private abbrev p752 (s : Local) := G s.r 4 5 2
private abbrev p765 (s : Local) := G s.r 4 6 5
private abbrev p775 (s : Local) := G s.r 4 7 5
private abbrev p776 (s : Local) := G s.r 4 7 6
private abbrev p778 (s : Local) := G s.r 4 7 8
private abbrev p779 (s : Local) := G s.r 4 7 9
private abbrev p785 (s : Local) := G s.r 4 8 5
private abbrev p786 (s : Local) := G s.r 4 8 6
private abbrev p787 (s : Local) := G s.r 4 8 7
private abbrev p791 (s : Local) := G s.r 4 9 1
private abbrev p795 (s : Local) := G s.r 4 9 5
private abbrev p798 (s : Local) := G s.r 4 9 8
private abbrev p801 (s : Local) := G s.r 5 0 1
private abbrev p812 (s : Local) := G s.r 5 1 2
private abbrev p813 (s : Local) := G s.r 5 1 3
private abbrev p823 (s : Local) := G s.r 5 2 3
private abbrev p834 (s : Local) := G s.r 5 3 4
private abbrev p849 (s : Local) := G s.r 5 4 9
private abbrev p884 (s : Local) := G s.r 5 8 4
private abbrev p891 (s : Local) := G s.r 5 9 1
private abbrev p901 (s : Local) := G s.r 6 0 1
private abbrev p902 (s : Local) := G s.r 6 0 2
private abbrev p903 (s : Local) := G s.r 6 0 3
private abbrev p908 (s : Local) := G s.r 6 0 8
private abbrev p909 (s : Local) := G s.r 6 0 9
private abbrev p910 (s : Local) := G s.r 6 1 0
private abbrev p912 (s : Local) := G s.r 6 1 2
private abbrev p913 (s : Local) := G s.r 6 1 3
private abbrev p914 (s : Local) := G s.r 6 1 4
private abbrev p915 (s : Local) := G s.r 6 1 5
private abbrev p919 (s : Local) := G s.r 6 1 9
private abbrev p921 (s : Local) := G s.r 6 2 1
private abbrev p923 (s : Local) := G s.r 6 2 3
private abbrev p924 (s : Local) := G s.r 6 2 4
private abbrev p925 (s : Local) := G s.r 6 2 5
private abbrev p929 (s : Local) := G s.r 6 2 9
private abbrev p932 (s : Local) := G s.r 6 3 2
private abbrev p934 (s : Local) := G s.r 6 3 4
private abbrev p935 (s : Local) := G s.r 6 3 5
private abbrev p939 (s : Local) := G s.r 6 3 9
private abbrev p943 (s : Local) := G s.r 6 4 3
private abbrev p945 (s : Local) := G s.r 6 4 5
private abbrev p948 (s : Local) := G s.r 6 4 8
private abbrev p949 (s : Local) := G s.r 6 4 9
private abbrev p957 (s : Local) := G s.r 6 5 7
private abbrev p958 (s : Local) := G s.r 6 5 8
private abbrev p959 (s : Local) := G s.r 6 5 9
private abbrev p971 (s : Local) := G s.r 6 7 1
private abbrev p980 (s : Local) := G s.r 6 8 0
private abbrev p981 (s : Local) := G s.r 6 8 1
private abbrev p985 (s : Local) := G s.r 6 8 5
private abbrev p987 (s : Local) := G s.r 6 8 7
private abbrev p990 (s : Local) := G s.r 6 9 0
private abbrev p991 (s : Local) := G s.r 6 9 1
private abbrev p992 (s : Local) := G s.r 6 9 2
private abbrev p993 (s : Local) := G s.r 6 9 3
private abbrev p995 (s : Local) := G s.r 6 9 5
private abbrev p997 (s : Local) := G s.r 6 9 7
private abbrev p998 (s : Local) := G s.r 6 9 8
private abbrev p1001 (s : Local) := G s.r 7 0 1
private abbrev p1002 (s : Local) := G s.r 7 0 2
private abbrev p1003 (s : Local) := G s.r 7 0 3
private abbrev p1005 (s : Local) := G s.r 7 0 5
private abbrev p1006 (s : Local) := G s.r 7 0 6
private abbrev p1008 (s : Local) := G s.r 7 0 8
private abbrev p1009 (s : Local) := G s.r 7 0 9
private abbrev p1010 (s : Local) := G s.r 7 1 0
private abbrev p1012 (s : Local) := G s.r 7 1 2
private abbrev p1013 (s : Local) := G s.r 7 1 3
private abbrev p1014 (s : Local) := G s.r 7 1 4
private abbrev p1015 (s : Local) := G s.r 7 1 5
private abbrev p1019 (s : Local) := G s.r 7 1 9
private abbrev p1020 (s : Local) := G s.r 7 2 0
private abbrev p1021 (s : Local) := G s.r 7 2 1
private abbrev p1023 (s : Local) := G s.r 7 2 3
private abbrev p1024 (s : Local) := G s.r 7 2 4
private abbrev p1025 (s : Local) := G s.r 7 2 5
private abbrev p1029 (s : Local) := G s.r 7 2 9
private abbrev p1030 (s : Local) := G s.r 7 3 0
private abbrev p1031 (s : Local) := G s.r 7 3 1
private abbrev p1032 (s : Local) := G s.r 7 3 2
private abbrev p1034 (s : Local) := G s.r 7 3 4
private abbrev p1035 (s : Local) := G s.r 7 3 5
private abbrev p1039 (s : Local) := G s.r 7 3 9
private abbrev p1042 (s : Local) := G s.r 7 4 2
private abbrev p1043 (s : Local) := G s.r 7 4 3
private abbrev p1045 (s : Local) := G s.r 7 4 5
private abbrev p1050 (s : Local) := G s.r 7 5 0
private abbrev p1051 (s : Local) := G s.r 7 5 1
private abbrev p1053 (s : Local) := G s.r 7 5 3
private abbrev p1054 (s : Local) := G s.r 7 5 4
private abbrev p1056 (s : Local) := G s.r 7 5 6
private abbrev p1058 (s : Local) := G s.r 7 5 8
private abbrev p1059 (s : Local) := G s.r 7 5 9
private abbrev p1069 (s : Local) := G s.r 7 6 9
private abbrev p1090 (s : Local) := G s.r 7 9 0
private abbrev p1091 (s : Local) := G s.r 7 9 1
private abbrev p1092 (s : Local) := G s.r 7 9 2
private abbrev p1093 (s : Local) := G s.r 7 9 3
private abbrev p1095 (s : Local) := G s.r 7 9 5
private abbrev p1096 (s : Local) := G s.r 7 9 6
private abbrev p1098 (s : Local) := G s.r 7 9 8
private abbrev p1101 (s : Local) := G s.r 8 0 1
private abbrev p1102 (s : Local) := G s.r 8 0 2
private abbrev p1103 (s : Local) := G s.r 8 0 3
private abbrev p1106 (s : Local) := G s.r 8 0 6
private abbrev p1107 (s : Local) := G s.r 8 0 7
private abbrev p1109 (s : Local) := G s.r 8 0 9
private abbrev p1110 (s : Local) := G s.r 8 1 0
private abbrev p1112 (s : Local) := G s.r 8 1 2
private abbrev p1113 (s : Local) := G s.r 8 1 3
private abbrev p1114 (s : Local) := G s.r 8 1 4
private abbrev p1115 (s : Local) := G s.r 8 1 5
private abbrev p1116 (s : Local) := G s.r 8 1 6
private abbrev p1119 (s : Local) := G s.r 8 1 9
private abbrev p1120 (s : Local) := G s.r 8 2 0
private abbrev p1121 (s : Local) := G s.r 8 2 1
private abbrev p1123 (s : Local) := G s.r 8 2 3
private abbrev p1124 (s : Local) := G s.r 8 2 4
private abbrev p1125 (s : Local) := G s.r 8 2 5
private abbrev p1126 (s : Local) := G s.r 8 2 6
private abbrev p1129 (s : Local) := G s.r 8 2 9
private abbrev p1130 (s : Local) := G s.r 8 3 0
private abbrev p1131 (s : Local) := G s.r 8 3 1
private abbrev p1132 (s : Local) := G s.r 8 3 2
private abbrev p1134 (s : Local) := G s.r 8 3 4
private abbrev p1135 (s : Local) := G s.r 8 3 5
private abbrev p1136 (s : Local) := G s.r 8 3 6
private abbrev p1137 (s : Local) := G s.r 8 3 7
private abbrev p1139 (s : Local) := G s.r 8 3 9
private abbrev p1141 (s : Local) := G s.r 8 4 1
private abbrev p1142 (s : Local) := G s.r 8 4 2
private abbrev p1143 (s : Local) := G s.r 8 4 3
private abbrev p1145 (s : Local) := G s.r 8 4 5
private abbrev p1146 (s : Local) := G s.r 8 4 6
private abbrev p1150 (s : Local) := G s.r 8 5 0
private abbrev p1151 (s : Local) := G s.r 8 5 1
private abbrev p1152 (s : Local) := G s.r 8 5 2
private abbrev p1153 (s : Local) := G s.r 8 5 3
private abbrev p1154 (s : Local) := G s.r 8 5 4
private abbrev p1156 (s : Local) := G s.r 8 5 6
private abbrev p1157 (s : Local) := G s.r 8 5 7
private abbrev p1159 (s : Local) := G s.r 8 5 9
private abbrev p1160 (s : Local) := G s.r 8 6 0
private abbrev p1165 (s : Local) := G s.r 8 6 5
private abbrev p1167 (s : Local) := G s.r 8 6 7
private abbrev p1169 (s : Local) := G s.r 8 6 9
private abbrev p1170 (s : Local) := G s.r 8 7 0
private abbrev p1179 (s : Local) := G s.r 8 7 9
private abbrev p1208 (s : Local) := G s.r 9 0 8
private abbrev p1210 (s : Local) := G s.r 9 1 0
private abbrev p1212 (s : Local) := G s.r 9 1 2
private abbrev p1213 (s : Local) := G s.r 9 1 3
private abbrev p1214 (s : Local) := G s.r 9 1 4
private abbrev p1215 (s : Local) := G s.r 9 1 5
private abbrev p1217 (s : Local) := G s.r 9 1 7
private abbrev p1218 (s : Local) := G s.r 9 1 8
private abbrev p1220 (s : Local) := G s.r 9 2 0
private abbrev p1221 (s : Local) := G s.r 9 2 1
private abbrev p1223 (s : Local) := G s.r 9 2 3
private abbrev p1224 (s : Local) := G s.r 9 2 4
private abbrev p1225 (s : Local) := G s.r 9 2 5
private abbrev p1226 (s : Local) := G s.r 9 2 6
private abbrev p1227 (s : Local) := G s.r 9 2 7
private abbrev p1228 (s : Local) := G s.r 9 2 8
private abbrev p1230 (s : Local) := G s.r 9 3 0
private abbrev p1231 (s : Local) := G s.r 9 3 1
private abbrev p1232 (s : Local) := G s.r 9 3 2
private abbrev p1234 (s : Local) := G s.r 9 3 4
private abbrev p1235 (s : Local) := G s.r 9 3 5
private abbrev p1236 (s : Local) := G s.r 9 3 6
private abbrev p1237 (s : Local) := G s.r 9 3 7
private abbrev p1238 (s : Local) := G s.r 9 3 8
private abbrev p1240 (s : Local) := G s.r 9 4 0
private abbrev p1241 (s : Local) := G s.r 9 4 1
private abbrev p1242 (s : Local) := G s.r 9 4 2
private abbrev p1243 (s : Local) := G s.r 9 4 3
private abbrev p1245 (s : Local) := G s.r 9 4 5
private abbrev p1246 (s : Local) := G s.r 9 4 6
private abbrev p1250 (s : Local) := G s.r 9 5 0
private abbrev p1251 (s : Local) := G s.r 9 5 1
private abbrev p1252 (s : Local) := G s.r 9 5 2
private abbrev p1253 (s : Local) := G s.r 9 5 3
private abbrev p1254 (s : Local) := G s.r 9 5 4
private abbrev p1256 (s : Local) := G s.r 9 5 6
private abbrev p1257 (s : Local) := G s.r 9 5 7
private abbrev p1258 (s : Local) := G s.r 9 5 8
private abbrev p1260 (s : Local) := G s.r 9 6 0
private abbrev p1261 (s : Local) := G s.r 9 6 1
private abbrev p1262 (s : Local) := G s.r 9 6 2
private abbrev p1263 (s : Local) := G s.r 9 6 3
private abbrev p1264 (s : Local) := G s.r 9 6 4
private abbrev p1265 (s : Local) := G s.r 9 6 5
private abbrev p1267 (s : Local) := G s.r 9 6 7
private abbrev p1268 (s : Local) := G s.r 9 6 8
private abbrev p1270 (s : Local) := G s.r 9 7 0
private abbrev p1271 (s : Local) := G s.r 9 7 1
private abbrev p1273 (s : Local) := G s.r 9 7 3
private abbrev p1275 (s : Local) := G s.r 9 7 5
private abbrev p1276 (s : Local) := G s.r 9 7 6
private abbrev p1278 (s : Local) := G s.r 9 7 8
private abbrev p1280 (s : Local) := G s.r 9 8 0

private theorem gtot (s : Local) (i j k : Fin 10) :
    ¬ G s.r i j k → ¬ G s.r i k j → False := by
  simp only [G]
  omega

private theorem gle (s : Local) (i j k : Fin 10) (t : Nat) :
    G s.r i j k → B s.r i j t → ¬ B s.r i k t → False := by
  simp only [G,B]
  omega

private def turn (t i : Fin 10) : Fin 10 :=
  ⟨(i.val + t.val) % 10, Nat.mod_lt _ (by decide)⟩

private theorem turn_off (t i j : Fin 10) :
    off (turn t i) (turn t j) = off i j := by
  simp only [off,turn]
  omega

private theorem ord (t i j k l : Fin 10) (hij : i < j) (hjk : j < k) (hkl : k < l) :
    (turn t i < turn t j ∧ turn t j < turn t k ∧ turn t k < turn t l) ∨
    (turn t j < turn t k ∧ turn t k < turn t l ∧ turn t l < turn t i) ∨
    (turn t k < turn t l ∧ turn t l < turn t i ∧ turn t i < turn t j) ∨
    (turn t l < turn t i ∧ turn t i < turn t j ∧ turn t j < turn t k) := by
  by_cases h : l.val + t.val < 10
  · left; simp only [turn,Fin.lt_def] at *; omega
  by_cases g : k.val + t.val < 10
  · right; right; right; simp only [turn,Fin.lt_def] at *; omega
  by_cases f : j.val + t.val < 10
  · right; right; left; simp only [turn,Fin.lt_def] at *; omega
  by_cases e : i.val + t.val < 10
  · right; left; simp only [turn,Fin.lt_def] at *; omega
  · left; simp only [turn,Fin.lt_def] at *; omega

private def rotate (s : Local) (t : Fin 10) : Local := by
  refine ⟨fun i j => s.r (turn t i) (turn t j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k l hij hjk hkl u v
    rcases ord t i j k l hij hjk hkl with e|e|e|e
    · exact s.a (turn t i) (turn t j) (turn t k) (turn t l) e.1 e.2.1 e.2.2 u v
    · exact s.d (turn t j) (turn t k) (turn t l) (turn t i) e.1 e.2.1 e.2.2 u v
    · exact s.b (turn t k) (turn t l) (turn t i) (turn t j) e.1 e.2.1 e.2.2 v u
    · exact s.c (turn t l) (turn t i) (turn t j) (turn t k) e.1 e.2.1 e.2.2 v u
  · intro i j k l hij hjk hkl u v
    rcases ord t i j k l hij hjk hkl with e|e|e|e
    · exact s.b (turn t i) (turn t j) (turn t k) (turn t l) e.1 e.2.1 e.2.2 u v
    · exact s.c (turn t j) (turn t k) (turn t l) (turn t i) e.1 e.2.1 e.2.2 u v
    · exact s.a (turn t k) (turn t l) (turn t i) (turn t j) e.1 e.2.1 e.2.2 v u
    · exact s.d (turn t l) (turn t i) (turn t j) (turn t k) e.1 e.2.1 e.2.2 v u
  · intro i j k l hij hjk hkl u v
    rcases ord t i j k l hij hjk hkl with e|e|e|e
    · exact s.c (turn t i) (turn t j) (turn t k) (turn t l) e.1 e.2.1 e.2.2 u v
    · exact s.a (turn t j) (turn t k) (turn t l) (turn t i) e.1 e.2.1 e.2.2 v u
    · exact s.d (turn t k) (turn t l) (turn t i) (turn t j) e.1 e.2.1 e.2.2 v u
    · exact s.b (turn t l) (turn t i) (turn t j) (turn t k) e.1 e.2.1 e.2.2 u v
  · intro i j k l hij hjk hkl u v
    rcases ord t i j k l hij hjk hkl with e|e|e|e
    · exact s.d (turn t i) (turn t j) (turn t k) (turn t l) e.1 e.2.1 e.2.2 u v
    · exact s.b (turn t j) (turn t k) (turn t l) (turn t i) e.1 e.2.1 e.2.2 v u
    · exact s.c (turn t k) (turn t l) (turn t i) (turn t j) e.1 e.2.1 e.2.2 v u
    · exact s.a (turn t l) (turn t i) (turn t j) (turn t k) e.1 e.2.1 e.2.2 u v
  · intro i a b c d ha hab hbc hcd u v w x y z
    exact s.e (turn t i) (turn t a) (turn t b) (turn t c) (turn t d)
      (by simpa only [turn_off] using ha) (by simpa only [turn_off] using hab)
      (by simpa only [turn_off] using hbc) (by simpa only [turn_off] using hcd) u v w x y z

private def rev (i : Fin 10) : Fin 10 := ⟨9 - i.val, by omega⟩

private theorem rev_lt {i j : Fin 10} (h : i < j) : rev j < rev i := by
  simp only [rev,Fin.lt_def] at *
  omega

private theorem rev_off (i j : Fin 10) (h : 0 < off i j) :
    off (rev i) (rev j) = 10 - off i j := by
  simp only [off,rev] at *
  omega

private def mirror (s : Local) : Local := by
  refine ⟨fun i j => s.r (rev i) (rev j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k l hij hjk hkl u v
    exact s.a (rev l) (rev k) (rev j) (rev i) (rev_lt hkl) (rev_lt hjk) (rev_lt hij) v u
  · intro i j k l hij hjk hkl u v
    exact s.b (rev l) (rev k) (rev j) (rev i) (rev_lt hkl) (rev_lt hjk) (rev_lt hij) v u
  · intro i j k l hij hjk hkl u v
    exact s.d (rev l) (rev k) (rev j) (rev i) (rev_lt hkl) (rev_lt hjk) (rev_lt hij) u v
  · intro i j k l hij hjk hkl u v
    exact s.c (rev l) (rev k) (rev j) (rev i) (rev_lt hkl) (rev_lt hjk) (rev_lt hij) u v
  · intro i a b c d ha hab hbc hcd u v w x y z
    have hb : 0 < off i b := Nat.lt_trans ha hab
    have hc : 0 < off i c := Nat.lt_trans hb hbc
    have hd : 0 < off i d := Nat.lt_trans hc hcd
    have he : off i d < 10 := Nat.mod_lt _ (by decide)
    exact s.e (rev i) (rev d) (rev c) (rev b) (rev a)
      (by rw [rev_off i d hd]; omega)
      (by rw [rev_off i d hd,rev_off i c hc]; omega)
      (by rw [rev_off i c hc,rev_off i b hb]; omega)
      (by rw [rev_off i b hb,rev_off i a ha]; omega) z y x w v u

private theorem q0 (s : Local) : p10 s → ¬p9 s → False := m s 0 3 1
private theorem q1 (s : Local) : p77 s → ¬p76 s → False := m s 2 5 2
private theorem q2 (s : Local) : p190 s → ¬p189 s → False := m s 6 3 1
private theorem q3 (s : Local) : p256 s → ¬p255 s → False := m s 8 5 1
private theorem q4 (s : Local) : p286 s → ¬p285 s → False := m s 9 5 1
private theorem q5 (s : Local) : p321 s → p612 s → False := s.a 0 1 2 3 (by decide) (by decide) (by decide)
private theorem q6 (s : Local) : p430 s → p503 s → False := s.b 0 1 2 3 (by decide) (by decide) (by decide)
private theorem q7 (s : Local) : p323 s → p432 s → False := s.c 0 1 2 3 (by decide) (by decide) (by decide)
private theorem q8 (s : Local) : p321 s → p712 s → False := s.a 0 1 2 4 (by decide) (by decide) (by decide)
private theorem q9 (s : Local) : p321 s → p912 s → False := s.a 0 1 2 6 (by decide) (by decide) (by decide)
private theorem q10 (s : Local) : p326 s → p462 s → False := s.c 0 1 2 6 (by decide) (by decide) (by decide)
private theorem q11 (s : Local) : p321 s → p1012 s → False := s.a 0 1 2 7 (by decide) (by decide) (by decide)
private theorem q12 (s : Local) : p321 s → p1112 s → False := s.a 0 1 2 8 (by decide) (by decide) (by decide)
private theorem q13 (s : Local) : p328 s → p482 s → False := s.c 0 1 2 8 (by decide) (by decide) (by decide)
private theorem q14 (s : Local) : p321 s → p1212 s → False := s.a 0 1 2 9 (by decide) (by decide) (by decide)
private theorem q15 (s : Local) : p490 s → p509 s → False := s.b 0 1 2 9 (by decide) (by decide) (by decide)
private theorem q16 (s : Local) : p329 s → p492 s → False := s.c 0 1 2 9 (by decide) (by decide) (by decide)
private theorem q17 (s : Local) : p1210 s → p501 s → False := s.d 0 1 2 9 (by decide) (by decide) (by decide)
private theorem q18 (s : Local) : p331 s → p713 s → False := s.a 0 1 3 4 (by decide) (by decide) (by decide)
private theorem q19 (s : Local) : p334 s → p443 s → False := s.c 0 1 3 4 (by decide) (by decide) (by decide)
private theorem q20 (s : Local) : p335 s → p453 s → False := s.c 0 1 3 5 (by decide) (by decide) (by decide)
private theorem q21 (s : Local) : p336 s → p463 s → False := s.c 0 1 3 6 (by decide) (by decide) (by decide)
private theorem q22 (s : Local) : p331 s → p1013 s → False := s.a 0 1 3 7 (by decide) (by decide) (by decide)
private theorem q23 (s : Local) : p337 s → p473 s → False := s.c 0 1 3 7 (by decide) (by decide) (by decide)
private theorem q24 (s : Local) : p331 s → p1113 s → False := s.a 0 1 3 8 (by decide) (by decide) (by decide)
private theorem q25 (s : Local) : p480 s → p608 s → False := s.b 0 1 3 8 (by decide) (by decide) (by decide)
private theorem q26 (s : Local) : p338 s → p483 s → False := s.c 0 1 3 8 (by decide) (by decide) (by decide)
private theorem q27 (s : Local) : p331 s → p1213 s → False := s.a 0 1 3 9 (by decide) (by decide) (by decide)
private theorem q28 (s : Local) : p339 s → p493 s → False := s.c 0 1 3 9 (by decide) (by decide) (by decide)
private theorem q29 (s : Local) : p345 s → p454 s → False := s.c 0 1 4 5 (by decide) (by decide) (by decide)
private theorem q30 (s : Local) : p341 s → p914 s → False := s.a 0 1 4 6 (by decide) (by decide) (by decide)
private theorem q31 (s : Local) : p346 s → p464 s → False := s.c 0 1 4 6 (by decide) (by decide) (by decide)
private theorem q32 (s : Local) : p341 s → p1014 s → False := s.a 0 1 4 7 (by decide) (by decide) (by decide)
private theorem q33 (s : Local) : p347 s → p474 s → False := s.c 0 1 4 7 (by decide) (by decide) (by decide)
private theorem q34 (s : Local) : p341 s → p1114 s → False := s.a 0 1 4 8 (by decide) (by decide) (by decide)
private theorem q35 (s : Local) : p348 s → p484 s → False := s.c 0 1 4 8 (by decide) (by decide) (by decide)
private theorem q36 (s : Local) : p341 s → p1214 s → False := s.a 0 1 4 9 (by decide) (by decide) (by decide)
private theorem q37 (s : Local) : p349 s → p494 s → False := s.c 0 1 4 9 (by decide) (by decide) (by decide)
private theorem q38 (s : Local) : p1210 s → p701 s → False := s.d 0 1 4 9 (by decide) (by decide) (by decide)
private theorem q39 (s : Local) : p356 s → p465 s → False := s.c 0 1 5 6 (by decide) (by decide) (by decide)
private theorem q40 (s : Local) : p910 s → p801 s → False := s.d 0 1 5 6 (by decide) (by decide) (by decide)
private theorem q41 (s : Local) : p357 s → p475 s → False := s.c 0 1 5 7 (by decide) (by decide) (by decide)
private theorem q42 (s : Local) : p351 s → p1115 s → False := s.a 0 1 5 8 (by decide) (by decide) (by decide)
private theorem q43 (s : Local) : p358 s → p485 s → False := s.c 0 1 5 8 (by decide) (by decide) (by decide)
private theorem q44 (s : Local) : p351 s → p1215 s → False := s.a 0 1 5 9 (by decide) (by decide) (by decide)
private theorem q45 (s : Local) : p367 s → p476 s → False := s.c 0 1 6 7 (by decide) (by decide) (by decide)
private theorem q46 (s : Local) : p1010 s → p901 s → False := s.d 0 1 6 7 (by decide) (by decide) (by decide)
private theorem q47 (s : Local) : p368 s → p486 s → False := s.c 0 1 6 8 (by decide) (by decide) (by decide)
private theorem q48 (s : Local) : p1110 s → p901 s → False := s.d 0 1 6 8 (by decide) (by decide) (by decide)
private theorem q49 (s : Local) : p1210 s → p901 s → False := s.d 0 1 6 9 (by decide) (by decide) (by decide)
private theorem q50 (s : Local) : p378 s → p487 s → False := s.c 0 1 7 8 (by decide) (by decide) (by decide)
private theorem q51 (s : Local) : p1110 s → p1001 s → False := s.d 0 1 7 8 (by decide) (by decide) (by decide)
private theorem q52 (s : Local) : p371 s → p1217 s → False := s.a 0 1 7 9 (by decide) (by decide) (by decide)
private theorem q53 (s : Local) : p379 s → p497 s → False := s.c 0 1 7 9 (by decide) (by decide) (by decide)
private theorem q54 (s : Local) : p1210 s → p1001 s → False := s.d 0 1 7 9 (by decide) (by decide) (by decide)
private theorem q55 (s : Local) : p381 s → p1218 s → False := s.a 0 1 8 9 (by decide) (by decide) (by decide)
private theorem q56 (s : Local) : p490 s → p1109 s → False := s.b 0 1 8 9 (by decide) (by decide) (by decide)
private theorem q57 (s : Local) : p389 s → p498 s → False := s.c 0 1 8 9 (by decide) (by decide) (by decide)
private theorem q58 (s : Local) : p1210 s → p1101 s → False := s.d 0 1 8 9 (by decide) (by decide) (by decide)
private theorem q59 (s : Local) : p332 s → p723 s → False := s.a 0 2 3 4 (by decide) (by decide) (by decide)
private theorem q60 (s : Local) : p334 s → p543 s → False := s.c 0 2 3 4 (by decide) (by decide) (by decide)
private theorem q61 (s : Local) : p332 s → p823 s → False := s.a 0 2 3 5 (by decide) (by decide) (by decide)
private theorem q62 (s : Local) : p335 s → p553 s → False := s.c 0 2 3 5 (by decide) (by decide) (by decide)
private theorem q63 (s : Local) : p332 s → p923 s → False := s.a 0 2 3 6 (by decide) (by decide) (by decide)
private theorem q64 (s : Local) : p332 s → p1023 s → False := s.a 0 2 3 7 (by decide) (by decide) (by decide)
private theorem q65 (s : Local) : p332 s → p1123 s → False := s.a 0 2 3 8 (by decide) (by decide) (by decide)
private theorem q66 (s : Local) : p332 s → p1223 s → False := s.a 0 2 3 9 (by decide) (by decide) (by decide)
private theorem q67 (s : Local) : p550 s → p705 s → False := s.b 0 2 4 5 (by decide) (by decide) (by decide)
private theorem q68 (s : Local) : p345 s → p554 s → False := s.c 0 2 4 5 (by decide) (by decide) (by decide)
private theorem q69 (s : Local) : p342 s → p924 s → False := s.a 0 2 4 6 (by decide) (by decide) (by decide)
private theorem q70 (s : Local) : p342 s → p1024 s → False := s.a 0 2 4 7 (by decide) (by decide) (by decide)
private theorem q71 (s : Local) : p342 s → p1124 s → False := s.a 0 2 4 8 (by decide) (by decide) (by decide)
private theorem q72 (s : Local) : p342 s → p1224 s → False := s.a 0 2 4 9 (by decide) (by decide) (by decide)
private theorem q73 (s : Local) : p352 s → p925 s → False := s.a 0 2 5 6 (by decide) (by decide) (by decide)
private theorem q74 (s : Local) : p356 s → p565 s → False := s.c 0 2 5 6 (by decide) (by decide) (by decide)
private theorem q75 (s : Local) : p352 s → p1025 s → False := s.a 0 2 5 7 (by decide) (by decide) (by decide)
private theorem q76 (s : Local) : p357 s → p575 s → False := s.c 0 2 5 7 (by decide) (by decide) (by decide)
private theorem q77 (s : Local) : p352 s → p1125 s → False := s.a 0 2 5 8 (by decide) (by decide) (by decide)
private theorem q78 (s : Local) : p352 s → p1225 s → False := s.a 0 2 5 9 (by decide) (by decide) (by decide)
private theorem q79 (s : Local) : p367 s → p576 s → False := s.c 0 2 6 7 (by decide) (by decide) (by decide)
private theorem q80 (s : Local) : p1020 s → p902 s → False := s.d 0 2 6 7 (by decide) (by decide) (by decide)
private theorem q81 (s : Local) : p362 s → p1126 s → False := s.a 0 2 6 8 (by decide) (by decide) (by decide)
private theorem q82 (s : Local) : p368 s → p586 s → False := s.c 0 2 6 8 (by decide) (by decide) (by decide)
private theorem q83 (s : Local) : p362 s → p1226 s → False := s.a 0 2 6 9 (by decide) (by decide) (by decide)
private theorem q84 (s : Local) : p1120 s → p1002 s → False := s.d 0 2 7 8 (by decide) (by decide) (by decide)
private theorem q85 (s : Local) : p372 s → p1227 s → False := s.a 0 2 7 9 (by decide) (by decide) (by decide)
private theorem q86 (s : Local) : p382 s → p1228 s → False := s.a 0 2 8 9 (by decide) (by decide) (by decide)
private theorem q87 (s : Local) : p389 s → p598 s → False := s.c 0 2 8 9 (by decide) (by decide) (by decide)
private theorem q88 (s : Local) : p1220 s → p1102 s → False := s.d 0 2 8 9 (by decide) (by decide) (by decide)
private theorem q89 (s : Local) : p343 s → p834 s → False := s.a 0 3 4 5 (by decide) (by decide) (by decide)
private theorem q90 (s : Local) : p650 s → p705 s → False := s.b 0 3 4 5 (by decide) (by decide) (by decide)
private theorem q91 (s : Local) : p343 s → p934 s → False := s.a 0 3 4 6 (by decide) (by decide) (by decide)
private theorem q92 (s : Local) : p343 s → p1034 s → False := s.a 0 3 4 7 (by decide) (by decide) (by decide)
private theorem q93 (s : Local) : p343 s → p1134 s → False := s.a 0 3 4 8 (by decide) (by decide) (by decide)
private theorem q94 (s : Local) : p343 s → p1234 s → False := s.a 0 3 4 9 (by decide) (by decide) (by decide)
private theorem q95 (s : Local) : p1230 s → p703 s → False := s.d 0 3 4 9 (by decide) (by decide) (by decide)
private theorem q96 (s : Local) : p353 s → p935 s → False := s.a 0 3 5 6 (by decide) (by decide) (by decide)
private theorem q97 (s : Local) : p356 s → p665 s → False := s.c 0 3 5 6 (by decide) (by decide) (by decide)
private theorem q98 (s : Local) : p353 s → p1035 s → False := s.a 0 3 5 7 (by decide) (by decide) (by decide)
private theorem q99 (s : Local) : p357 s → p675 s → False := s.c 0 3 5 7 (by decide) (by decide) (by decide)
private theorem q100 (s : Local) : p353 s → p1135 s → False := s.a 0 3 5 8 (by decide) (by decide) (by decide)
private theorem q101 (s : Local) : p353 s → p1235 s → False := s.a 0 3 5 9 (by decide) (by decide) (by decide)
private theorem q102 (s : Local) : p367 s → p676 s → False := s.c 0 3 6 7 (by decide) (by decide) (by decide)
private theorem q103 (s : Local) : p1030 s → p903 s → False := s.d 0 3 6 7 (by decide) (by decide) (by decide)
private theorem q104 (s : Local) : p363 s → p1236 s → False := s.a 0 3 6 9 (by decide) (by decide) (by decide)
private theorem q105 (s : Local) : p373 s → p1137 s → False := s.a 0 3 7 8 (by decide) (by decide) (by decide)
private theorem q106 (s : Local) : p1130 s → p1003 s → False := s.d 0 3 7 8 (by decide) (by decide) (by decide)
private theorem q107 (s : Local) : p373 s → p1237 s → False := s.a 0 3 7 9 (by decide) (by decide) (by decide)
private theorem q108 (s : Local) : p383 s → p1238 s → False := s.a 0 3 8 9 (by decide) (by decide) (by decide)
private theorem q109 (s : Local) : p1230 s → p1103 s → False := s.d 0 3 8 9 (by decide) (by decide) (by decide)
private theorem q110 (s : Local) : p356 s → p765 s → False := s.c 0 4 5 6 (by decide) (by decide) (by decide)
private theorem q111 (s : Local) : p354 s → p1045 s → False := s.a 0 4 5 7 (by decide) (by decide) (by decide)
private theorem q112 (s : Local) : p357 s → p775 s → False := s.c 0 4 5 7 (by decide) (by decide) (by decide)
private theorem q113 (s : Local) : p354 s → p1145 s → False := s.a 0 4 5 8 (by decide) (by decide) (by decide)
private theorem q114 (s : Local) : p358 s → p785 s → False := s.c 0 4 5 8 (by decide) (by decide) (by decide)
private theorem q115 (s : Local) : p354 s → p1245 s → False := s.a 0 4 5 9 (by decide) (by decide) (by decide)
private theorem q116 (s : Local) : p367 s → p776 s → False := s.c 0 4 6 7 (by decide) (by decide) (by decide)
private theorem q117 (s : Local) : p364 s → p1246 s → False := s.a 0 4 6 9 (by decide) (by decide) (by decide)
private theorem q118 (s : Local) : p365 s → p1256 s → False := s.a 0 5 6 9 (by decide) (by decide) (by decide)
private theorem q119 (s : Local) : p1150 s → p1005 s → False := s.d 0 5 7 8 (by decide) (by decide) (by decide)
private theorem q120 (s : Local) : p375 s → p1257 s → False := s.a 0 5 7 9 (by decide) (by decide) (by decide)
private theorem q121 (s : Local) : p385 s → p1258 s → False := s.a 0 5 8 9 (by decide) (by decide) (by decide)
private theorem q122 (s : Local) : p376 s → p1167 s → False := s.a 0 6 7 8 (by decide) (by decide) (by decide)
private theorem q123 (s : Local) : p980 s → p1008 s → False := s.b 0 6 7 8 (by decide) (by decide) (by decide)
private theorem q124 (s : Local) : p1160 s → p1006 s → False := s.d 0 6 7 8 (by decide) (by decide) (by decide)
private theorem q125 (s : Local) : p376 s → p1267 s → False := s.a 0 6 7 9 (by decide) (by decide) (by decide)
private theorem q126 (s : Local) : p990 s → p1009 s → False := s.b 0 6 7 9 (by decide) (by decide) (by decide)
private theorem q127 (s : Local) : p386 s → p1268 s → False := s.a 0 6 8 9 (by decide) (by decide) (by decide)
private theorem q128 (s : Local) : p990 s → p1109 s → False := s.b 0 6 8 9 (by decide) (by decide) (by decide)
private theorem q129 (s : Local) : p389 s → p998 s → False := s.c 0 6 8 9 (by decide) (by decide) (by decide)
private theorem q130 (s : Local) : p1260 s → p1106 s → False := s.d 0 6 8 9 (by decide) (by decide) (by decide)
private theorem q131 (s : Local) : p387 s → p1278 s → False := s.a 0 7 8 9 (by decide) (by decide) (by decide)
private theorem q132 (s : Local) : p1090 s → p1109 s → False := s.b 0 7 8 9 (by decide) (by decide) (by decide)
private theorem q133 (s : Local) : p389 s → p1098 s → False := s.c 0 7 8 9 (by decide) (by decide) (by decide)
private theorem q134 (s : Local) : p1270 s → p1107 s → False := s.d 0 7 8 9 (by decide) (by decide) (by decide)
private theorem q135 (s : Local) : p432 s → p723 s → False := s.a 1 2 3 4 (by decide) (by decide) (by decide)
private theorem q136 (s : Local) : p541 s → p614 s → False := s.b 1 2 3 4 (by decide) (by decide) (by decide)
private theorem q137 (s : Local) : p434 s → p543 s → False := s.c 1 2 3 4 (by decide) (by decide) (by decide)
private theorem q138 (s : Local) : p432 s → p823 s → False := s.a 1 2 3 5 (by decide) (by decide) (by decide)
private theorem q139 (s : Local) : p435 s → p553 s → False := s.c 1 2 3 5 (by decide) (by decide) (by decide)
private theorem q140 (s : Local) : p432 s → p923 s → False := s.a 1 2 3 6 (by decide) (by decide) (by decide)
private theorem q141 (s : Local) : p432 s → p1023 s → False := s.a 1 2 3 7 (by decide) (by decide) (by decide)
private theorem q142 (s : Local) : p1021 s → p612 s → False := s.d 1 2 3 7 (by decide) (by decide) (by decide)
private theorem q143 (s : Local) : p432 s → p1123 s → False := s.a 1 2 3 8 (by decide) (by decide) (by decide)
private theorem q144 (s : Local) : p432 s → p1223 s → False := s.a 1 2 3 9 (by decide) (by decide) (by decide)
private theorem q145 (s : Local) : p439 s → p593 s → False := s.c 1 2 3 9 (by decide) (by decide) (by decide)
private theorem q146 (s : Local) : p445 s → p554 s → False := s.c 1 2 4 5 (by decide) (by decide) (by decide)
private theorem q147 (s : Local) : p446 s → p564 s → False := s.c 1 2 4 6 (by decide) (by decide) (by decide)
private theorem q148 (s : Local) : p921 s → p712 s → False := s.d 1 2 4 6 (by decide) (by decide) (by decide)
private theorem q149 (s : Local) : p442 s → p1024 s → False := s.a 1 2 4 7 (by decide) (by decide) (by decide)
private theorem q150 (s : Local) : p1021 s → p712 s → False := s.d 1 2 4 7 (by decide) (by decide) (by decide)
private theorem q151 (s : Local) : p1121 s → p712 s → False := s.d 1 2 4 8 (by decide) (by decide) (by decide)
private theorem q152 (s : Local) : p442 s → p1224 s → False := s.a 1 2 4 9 (by decide) (by decide) (by decide)
private theorem q153 (s : Local) : p1221 s → p712 s → False := s.d 1 2 4 9 (by decide) (by decide) (by decide)
private theorem q154 (s : Local) : p456 s → p565 s → False := s.c 1 2 5 6 (by decide) (by decide) (by decide)
private theorem q155 (s : Local) : p921 s → p812 s → False := s.d 1 2 5 6 (by decide) (by decide) (by decide)
private theorem q156 (s : Local) : p457 s → p575 s → False := s.c 1 2 5 7 (by decide) (by decide) (by decide)
private theorem q157 (s : Local) : p458 s → p585 s → False := s.c 1 2 5 8 (by decide) (by decide) (by decide)
private theorem q158 (s : Local) : p452 s → p1225 s → False := s.a 1 2 5 9 (by decide) (by decide) (by decide)
private theorem q159 (s : Local) : p459 s → p595 s → False := s.c 1 2 5 9 (by decide) (by decide) (by decide)
private theorem q160 (s : Local) : p1021 s → p912 s → False := s.d 1 2 6 7 (by decide) (by decide) (by decide)
private theorem q161 (s : Local) : p468 s → p586 s → False := s.c 1 2 6 8 (by decide) (by decide) (by decide)
private theorem q162 (s : Local) : p1121 s → p912 s → False := s.d 1 2 6 8 (by decide) (by decide) (by decide)
private theorem q163 (s : Local) : p1221 s → p912 s → False := s.d 1 2 6 9 (by decide) (by decide) (by decide)
private theorem q164 (s : Local) : p478 s → p587 s → False := s.c 1 2 7 8 (by decide) (by decide) (by decide)
private theorem q165 (s : Local) : p1121 s → p1012 s → False := s.d 1 2 7 8 (by decide) (by decide) (by decide)
private theorem q166 (s : Local) : p1221 s → p1012 s → False := s.d 1 2 7 9 (by decide) (by decide) (by decide)
private theorem q167 (s : Local) : p591 s → p1119 s → False := s.b 1 2 8 9 (by decide) (by decide) (by decide)
private theorem q168 (s : Local) : p1221 s → p1112 s → False := s.d 1 2 8 9 (by decide) (by decide) (by decide)
private theorem q169 (s : Local) : p651 s → p715 s → False := s.b 1 3 4 5 (by decide) (by decide) (by decide)
private theorem q170 (s : Local) : p443 s → p934 s → False := s.a 1 3 4 6 (by decide) (by decide) (by decide)
private theorem q171 (s : Local) : p443 s → p1034 s → False := s.a 1 3 4 7 (by decide) (by decide) (by decide)
private theorem q172 (s : Local) : p1031 s → p713 s → False := s.d 1 3 4 7 (by decide) (by decide) (by decide)
private theorem q173 (s : Local) : p443 s → p1234 s → False := s.a 1 3 4 9 (by decide) (by decide) (by decide)
private theorem q174 (s : Local) : p456 s → p665 s → False := s.c 1 3 5 6 (by decide) (by decide) (by decide)
private theorem q175 (s : Local) : p453 s → p1035 s → False := s.a 1 3 5 7 (by decide) (by decide) (by decide)
private theorem q176 (s : Local) : p1131 s → p813 s → False := s.d 1 3 5 8 (by decide) (by decide) (by decide)
private theorem q177 (s : Local) : p453 s → p1235 s → False := s.a 1 3 5 9 (by decide) (by decide) (by decide)
private theorem q178 (s : Local) : p1031 s → p913 s → False := s.d 1 3 6 7 (by decide) (by decide) (by decide)
private theorem q179 (s : Local) : p1131 s → p913 s → False := s.d 1 3 6 8 (by decide) (by decide) (by decide)
private theorem q180 (s : Local) : p1231 s → p913 s → False := s.d 1 3 6 9 (by decide) (by decide) (by decide)
private theorem q181 (s : Local) : p1131 s → p1013 s → False := s.d 1 3 7 8 (by decide) (by decide) (by decide)
private theorem q182 (s : Local) : p1231 s → p1013 s → False := s.d 1 3 7 9 (by decide) (by decide) (by decide)
private theorem q183 (s : Local) : p1231 s → p1113 s → False := s.d 1 3 8 9 (by decide) (by decide) (by decide)
private theorem q184 (s : Local) : p454 s → p1045 s → False := s.a 1 4 5 7 (by decide) (by decide) (by decide)
private theorem q185 (s : Local) : p454 s → p1145 s → False := s.a 1 4 5 8 (by decide) (by decide) (by decide)
private theorem q186 (s : Local) : p458 s → p785 s → False := s.c 1 4 5 8 (by decide) (by decide) (by decide)
private theorem q187 (s : Local) : p454 s → p1245 s → False := s.a 1 4 5 9 (by decide) (by decide) (by decide)
private theorem q188 (s : Local) : p467 s → p776 s → False := s.c 1 4 6 7 (by decide) (by decide) (by decide)
private theorem q189 (s : Local) : p468 s → p786 s → False := s.c 1 4 6 8 (by decide) (by decide) (by decide)
private theorem q190 (s : Local) : p464 s → p1246 s → False := s.a 1 4 6 9 (by decide) (by decide) (by decide)
private theorem q191 (s : Local) : p1141 s → p1014 s → False := s.d 1 4 7 8 (by decide) (by decide) (by decide)
private theorem q192 (s : Local) : p1241 s → p1114 s → False := s.d 1 4 8 9 (by decide) (by decide) (by decide)
private theorem q193 (s : Local) : p465 s → p1056 s → False := s.a 1 5 6 7 (by decide) (by decide) (by decide)
private theorem q194 (s : Local) : p1051 s → p915 s → False := s.d 1 5 6 7 (by decide) (by decide) (by decide)
private theorem q195 (s : Local) : p465 s → p1156 s → False := s.a 1 5 6 8 (by decide) (by decide) (by decide)
private theorem q196 (s : Local) : p1151 s → p915 s → False := s.d 1 5 6 8 (by decide) (by decide) (by decide)
private theorem q197 (s : Local) : p465 s → p1256 s → False := s.a 1 5 6 9 (by decide) (by decide) (by decide)
private theorem q198 (s : Local) : p891 s → p919 s → False := s.b 1 5 6 9 (by decide) (by decide) (by decide)
private theorem q199 (s : Local) : p475 s → p1157 s → False := s.a 1 5 7 8 (by decide) (by decide) (by decide)
private theorem q200 (s : Local) : p1151 s → p1015 s → False := s.d 1 5 7 8 (by decide) (by decide) (by decide)
private theorem q201 (s : Local) : p475 s → p1257 s → False := s.a 1 5 7 9 (by decide) (by decide) (by decide)
private theorem q202 (s : Local) : p1251 s → p1015 s → False := s.d 1 5 7 9 (by decide) (by decide) (by decide)
private theorem q203 (s : Local) : p485 s → p1258 s → False := s.a 1 5 8 9 (by decide) (by decide) (by decide)
private theorem q204 (s : Local) : p1251 s → p1115 s → False := s.d 1 5 8 9 (by decide) (by decide) (by decide)
private theorem q205 (s : Local) : p476 s → p1167 s → False := s.a 1 6 7 8 (by decide) (by decide) (by decide)
private theorem q206 (s : Local) : p476 s → p1267 s → False := s.a 1 6 7 9 (by decide) (by decide) (by decide)
private theorem q207 (s : Local) : p991 s → p1019 s → False := s.b 1 6 7 9 (by decide) (by decide) (by decide)
private theorem q208 (s : Local) : p486 s → p1268 s → False := s.a 1 6 8 9 (by decide) (by decide) (by decide)
private theorem q209 (s : Local) : p489 s → p998 s → False := s.c 1 6 8 9 (by decide) (by decide) (by decide)
private theorem q210 (s : Local) : p1261 s → p1116 s → False := s.d 1 6 8 9 (by decide) (by decide) (by decide)
private theorem q211 (s : Local) : p487 s → p1278 s → False := s.a 1 7 8 9 (by decide) (by decide) (by decide)
private theorem q212 (s : Local) : p1091 s → p1119 s → False := s.b 1 7 8 9 (by decide) (by decide) (by decide)
private theorem q213 (s : Local) : p652 s → p725 s → False := s.b 2 3 4 5 (by decide) (by decide) (by decide)
private theorem q214 (s : Local) : p545 s → p654 s → False := s.c 2 3 4 5 (by decide) (by decide) (by decide)
private theorem q215 (s : Local) : p932 s → p723 s → False := s.d 2 3 4 6 (by decide) (by decide) (by decide)
private theorem q216 (s : Local) : p543 s → p1034 s → False := s.a 2 3 4 7 (by decide) (by decide) (by decide)
private theorem q217 (s : Local) : p1032 s → p723 s → False := s.d 2 3 4 7 (by decide) (by decide) (by decide)
private theorem q218 (s : Local) : p543 s → p1134 s → False := s.a 2 3 4 8 (by decide) (by decide) (by decide)
private theorem q219 (s : Local) : p543 s → p1234 s → False := s.a 2 3 4 9 (by decide) (by decide) (by decide)
private theorem q220 (s : Local) : p932 s → p823 s → False := s.d 2 3 5 6 (by decide) (by decide) (by decide)
private theorem q221 (s : Local) : p553 s → p1035 s → False := s.a 2 3 5 7 (by decide) (by decide) (by decide)
private theorem q222 (s : Local) : p1032 s → p823 s → False := s.d 2 3 5 7 (by decide) (by decide) (by decide)
private theorem q223 (s : Local) : p1232 s → p823 s → False := s.d 2 3 5 9 (by decide) (by decide) (by decide)
private theorem q224 (s : Local) : p567 s → p676 s → False := s.c 2 3 6 7 (by decide) (by decide) (by decide)
private theorem q225 (s : Local) : p1032 s → p923 s → False := s.d 2 3 6 7 (by decide) (by decide) (by decide)
private theorem q226 (s : Local) : p1132 s → p923 s → False := s.d 2 3 6 8 (by decide) (by decide) (by decide)
private theorem q227 (s : Local) : p1232 s → p923 s → False := s.d 2 3 6 9 (by decide) (by decide) (by decide)
private theorem q228 (s : Local) : p578 s → p687 s → False := s.c 2 3 7 8 (by decide) (by decide) (by decide)
private theorem q229 (s : Local) : p1132 s → p1023 s → False := s.d 2 3 7 8 (by decide) (by decide) (by decide)
private theorem q230 (s : Local) : p1232 s → p1023 s → False := s.d 2 3 7 9 (by decide) (by decide) (by decide)
private theorem q231 (s : Local) : p1232 s → p1123 s → False := s.d 2 3 8 9 (by decide) (by decide) (by decide)
private theorem q232 (s : Local) : p554 s → p945 s → False := s.a 2 4 5 6 (by decide) (by decide) (by decide)
private theorem q233 (s : Local) : p556 s → p765 s → False := s.c 2 4 5 6 (by decide) (by decide) (by decide)
private theorem q234 (s : Local) : p554 s → p1045 s → False := s.a 2 4 5 7 (by decide) (by decide) (by decide)
private theorem q235 (s : Local) : p557 s → p775 s → False := s.c 2 4 5 7 (by decide) (by decide) (by decide)
private theorem q236 (s : Local) : p554 s → p1145 s → False := s.a 2 4 5 8 (by decide) (by decide) (by decide)
private theorem q237 (s : Local) : p554 s → p1245 s → False := s.a 2 4 5 9 (by decide) (by decide) (by decide)
private theorem q238 (s : Local) : p1042 s → p924 s → False := s.d 2 4 6 7 (by decide) (by decide) (by decide)
private theorem q239 (s : Local) : p568 s → p786 s → False := s.c 2 4 6 8 (by decide) (by decide) (by decide)
private theorem q240 (s : Local) : p564 s → p1246 s → False := s.a 2 4 6 9 (by decide) (by decide) (by decide)
private theorem q241 (s : Local) : p1242 s → p924 s → False := s.d 2 4 6 9 (by decide) (by decide) (by decide)
private theorem q242 (s : Local) : p578 s → p787 s → False := s.c 2 4 7 8 (by decide) (by decide) (by decide)
private theorem q243 (s : Local) : p1142 s → p1024 s → False := s.d 2 4 7 8 (by decide) (by decide) (by decide)
private theorem q244 (s : Local) : p1242 s → p1024 s → False := s.d 2 4 7 9 (by decide) (by decide) (by decide)
private theorem q245 (s : Local) : p589 s → p798 s → False := s.c 2 4 8 9 (by decide) (by decide) (by decide)
private theorem q246 (s : Local) : p1242 s → p1124 s → False := s.d 2 4 8 9 (by decide) (by decide) (by decide)
private theorem q247 (s : Local) : p565 s → p1056 s → False := s.a 2 5 6 7 (by decide) (by decide) (by decide)
private theorem q248 (s : Local) : p565 s → p1156 s → False := s.a 2 5 6 8 (by decide) (by decide) (by decide)
private theorem q249 (s : Local) : p575 s → p1157 s → False := s.a 2 5 7 8 (by decide) (by decide) (by decide)
private theorem q250 (s : Local) : p1152 s → p1025 s → False := s.d 2 5 7 8 (by decide) (by decide) (by decide)
private theorem q251 (s : Local) : p575 s → p1257 s → False := s.a 2 5 7 9 (by decide) (by decide) (by decide)
private theorem q252 (s : Local) : p1252 s → p1025 s → False := s.d 2 5 7 9 (by decide) (by decide) (by decide)
private theorem q253 (s : Local) : p1252 s → p1125 s → False := s.d 2 5 8 9 (by decide) (by decide) (by decide)
private theorem q254 (s : Local) : p576 s → p1167 s → False := s.a 2 6 7 8 (by decide) (by decide) (by decide)
private theorem q255 (s : Local) : p578 s → p987 s → False := s.c 2 6 7 8 (by decide) (by decide) (by decide)
private theorem q256 (s : Local) : p576 s → p1267 s → False := s.a 2 6 7 9 (by decide) (by decide) (by decide)
private theorem q257 (s : Local) : p992 s → p1029 s → False := s.b 2 6 7 9 (by decide) (by decide) (by decide)
private theorem q258 (s : Local) : p586 s → p1268 s → False := s.a 2 6 8 9 (by decide) (by decide) (by decide)
private theorem q259 (s : Local) : p1262 s → p1126 s → False := s.d 2 6 8 9 (by decide) (by decide) (by decide)
private theorem q260 (s : Local) : p587 s → p1278 s → False := s.a 2 7 8 9 (by decide) (by decide) (by decide)
private theorem q261 (s : Local) : p1092 s → p1129 s → False := s.b 2 7 8 9 (by decide) (by decide) (by decide)
private theorem q262 (s : Local) : p943 s → p834 s → False := s.d 3 4 5 6 (by decide) (by decide) (by decide)
private theorem q263 (s : Local) : p654 s → p1045 s → False := s.a 3 4 5 7 (by decide) (by decide) (by decide)
private theorem q264 (s : Local) : p1043 s → p834 s → False := s.d 3 4 5 7 (by decide) (by decide) (by decide)
private theorem q265 (s : Local) : p654 s → p1245 s → False := s.a 3 4 5 9 (by decide) (by decide) (by decide)
private theorem q266 (s : Local) : p667 s → p776 s → False := s.c 3 4 6 7 (by decide) (by decide) (by decide)
private theorem q267 (s : Local) : p1043 s → p934 s → False := s.d 3 4 6 7 (by decide) (by decide) (by decide)
private theorem q268 (s : Local) : p1143 s → p934 s → False := s.d 3 4 6 8 (by decide) (by decide) (by decide)
private theorem q269 (s : Local) : p1243 s → p934 s → False := s.d 3 4 6 9 (by decide) (by decide) (by decide)
private theorem q270 (s : Local) : p678 s → p787 s → False := s.c 3 4 7 8 (by decide) (by decide) (by decide)
private theorem q271 (s : Local) : p1143 s → p1034 s → False := s.d 3 4 7 8 (by decide) (by decide) (by decide)
private theorem q272 (s : Local) : p1243 s → p1034 s → False := s.d 3 4 7 9 (by decide) (by decide) (by decide)
private theorem q273 (s : Local) : p1243 s → p1134 s → False := s.d 3 4 8 9 (by decide) (by decide) (by decide)
private theorem q274 (s : Local) : p665 s → p1056 s → False := s.a 3 5 6 7 (by decide) (by decide) (by decide)
private theorem q275 (s : Local) : p1053 s → p935 s → False := s.d 3 5 6 7 (by decide) (by decide) (by decide)
private theorem q276 (s : Local) : p665 s → p1156 s → False := s.a 3 5 6 8 (by decide) (by decide) (by decide)
private theorem q277 (s : Local) : p1153 s → p935 s → False := s.d 3 5 6 8 (by decide) (by decide) (by decide)
private theorem q278 (s : Local) : p665 s → p1256 s → False := s.a 3 5 6 9 (by decide) (by decide) (by decide)
private theorem q279 (s : Local) : p1153 s → p1035 s → False := s.d 3 5 7 8 (by decide) (by decide) (by decide)
private theorem q280 (s : Local) : p1253 s → p1035 s → False := s.d 3 5 7 9 (by decide) (by decide) (by decide)
private theorem q281 (s : Local) : p685 s → p1258 s → False := s.a 3 5 8 9 (by decide) (by decide) (by decide)
private theorem q282 (s : Local) : p1253 s → p1135 s → False := s.d 3 5 8 9 (by decide) (by decide) (by decide)
private theorem q283 (s : Local) : p676 s → p1167 s → False := s.a 3 6 7 8 (by decide) (by decide) (by decide)
private theorem q284 (s : Local) : p993 s → p1039 s → False := s.b 3 6 7 9 (by decide) (by decide) (by decide)
private theorem q285 (s : Local) : p1263 s → p1136 s → False := s.d 3 6 8 9 (by decide) (by decide) (by decide)
private theorem q286 (s : Local) : p1093 s → p1139 s → False := s.b 3 7 8 9 (by decide) (by decide) (by decide)
private theorem q287 (s : Local) : p1273 s → p1137 s → False := s.d 3 7 8 9 (by decide) (by decide) (by decide)
private theorem q288 (s : Local) : p1054 s → p945 s → False := s.d 4 5 6 7 (by decide) (by decide) (by decide)
private theorem q289 (s : Local) : p765 s → p1156 s → False := s.a 4 5 6 8 (by decide) (by decide) (by decide)
private theorem q290 (s : Local) : p884 s → p948 s → False := s.b 4 5 6 8 (by decide) (by decide) (by decide)
private theorem q291 (s : Local) : p1154 s → p945 s → False := s.d 4 5 6 8 (by decide) (by decide) (by decide)
private theorem q292 (s : Local) : p1254 s → p945 s → False := s.d 4 5 6 9 (by decide) (by decide) (by decide)
private theorem q293 (s : Local) : p775 s → p1157 s → False := s.a 4 5 7 8 (by decide) (by decide) (by decide)
private theorem q294 (s : Local) : p1154 s → p1045 s → False := s.d 4 5 7 8 (by decide) (by decide) (by decide)
private theorem q295 (s : Local) : p775 s → p1257 s → False := s.a 4 5 7 9 (by decide) (by decide) (by decide)
private theorem q296 (s : Local) : p1254 s → p1045 s → False := s.d 4 5 7 9 (by decide) (by decide) (by decide)
private theorem q297 (s : Local) : p1254 s → p1145 s → False := s.d 4 5 8 9 (by decide) (by decide) (by decide)
private theorem q298 (s : Local) : p776 s → p1167 s → False := s.a 4 6 7 8 (by decide) (by decide) (by decide)
private theorem q299 (s : Local) : p778 s → p987 s → False := s.c 4 6 7 8 (by decide) (by decide) (by decide)
private theorem q300 (s : Local) : p1264 s → p1146 s → False := s.d 4 6 8 9 (by decide) (by decide) (by decide)
private theorem q301 (s : Local) : p787 s → p1278 s → False := s.a 4 7 8 9 (by decide) (by decide) (by decide)
private theorem q302 (s : Local) : p985 s → p1058 s → False := s.b 5 6 7 8 (by decide) (by decide) (by decide)
private theorem q303 (s : Local) : p1165 s → p1056 s → False := s.d 5 6 7 8 (by decide) (by decide) (by decide)
private theorem q304 (s : Local) : p995 s → p1059 s → False := s.b 5 6 7 9 (by decide) (by decide) (by decide)
private theorem q305 (s : Local) : p1265 s → p1056 s → False := s.d 5 6 7 9 (by decide) (by decide) (by decide)
private theorem q306 (s : Local) : p1265 s → p1156 s → False := s.d 5 6 8 9 (by decide) (by decide) (by decide)
private theorem q307 (s : Local) : p1095 s → p1159 s → False := s.b 5 7 8 9 (by decide) (by decide) (by decide)
private theorem q308 (s : Local) : p1275 s → p1157 s → False := s.d 5 7 8 9 (by decide) (by decide) (by decide)
private theorem q309 (s : Local) : p987 s → p1278 s → False := s.a 6 7 8 9 (by decide) (by decide) (by decide)
private theorem q310 (s : Local) : p1096 s → p1169 s → False := s.b 6 7 8 9 (by decide) (by decide) (by decide)
private theorem q311 (s : Local) : p1276 s → p1167 s → False := s.d 6 7 8 9 (by decide) (by decide) (by decide)
private theorem q312 (s : Local) : p406 s → p901 s → p908 s → p1106 s → p1109 s → p1208 s → False := s.e 0 1 6 8 9 (by decide) (by decide) (by decide) (by decide)
private theorem q313 (s : Local) : p517 s → p1012 s → p1019 s → p1217 s → p1210 s → p319 s → False := s.e 1 2 7 9 0 (by decide) (by decide) (by decide) (by decide)
private theorem q314 (s : Local) : p518 s → p1112 s → p1119 s → p1218 s → p1210 s → p319 s → False := s.e 1 2 8 9 0 (by decide) (by decide) (by decide) (by decide)
private theorem q315 (s : Local) : p718 s → p1114 s → p1119 s → p1218 s → p1210 s → p319 s → False := s.e 1 4 8 9 0 (by decide) (by decide) (by decide) (by decide)
private theorem q316 (s : Local) : p626 s → p923 s → p929 s → p1226 s → p1221 s → p429 s → False := s.e 2 3 6 9 1 (by decide) (by decide) (by decide) (by decide)
private theorem q317 (s : Local) : p627 s → p1023 s → p1029 s → p1227 s → p1221 s → p429 s → False := s.e 2 3 7 9 1 (by decide) (by decide) (by decide) (by decide)
private theorem q318 (s : Local) : p627 s → p1023 s → p1020 s → p327 s → p321 s → p420 s → False := s.e 2 3 7 0 1 (by decide) (by decide) (by decide) (by decide)
private theorem q319 (s : Local) : p727 s → p1024 s → p1029 s → p1227 s → p1221 s → p429 s → False := s.e 2 4 7 9 1 (by decide) (by decide) (by decide) (by decide)
private theorem q320 (s : Local) : p736 s → p934 s → p939 s → p1236 s → p1231 s → p439 s → False := s.e 3 4 6 9 1 (by decide) (by decide) (by decide) (by decide)
private theorem q321 (s : Local) : p737 s → p1034 s → p1039 s → p1237 s → p1231 s → p439 s → False := s.e 3 4 7 9 1 (by decide) (by decide) (by decide) (by decide)
private theorem q322 (s : Local) : p737 s → p1034 s → p1031 s → p437 s → p432 s → p531 s → False := s.e 3 4 7 1 2 (by decide) (by decide) (by decide) (by decide)
private theorem q323 (s : Local) : p738 s → p1134 s → p1130 s → p338 s → p332 s → p530 s → False := s.e 3 4 8 0 2 (by decide) (by decide) (by decide) (by decide)
private theorem q324 (s : Local) : p948 s → p1146 s → p1141 s → p448 s → p443 s → p641 s → False := s.e 4 6 8 1 3 (by decide) (by decide) (by decide) (by decide)
private theorem q325 (s : Local) : p949 s → p1246 s → p1241 s → p449 s → p443 s → p641 s → False := s.e 4 6 9 1 3 (by decide) (by decide) (by decide) (by decide)
private theorem q326 (s : Local) : p957 s → p1056 s → p1058 s → p1157 s → p1150 s → p358 s → False := s.e 5 6 7 8 0 (by decide) (by decide) (by decide) (by decide)
private theorem q327 (s : Local) : p957 s → p1056 s → p1058 s → p1157 s → p1153 s → p658 s → False := s.e 5 6 7 8 3 (by decide) (by decide) (by decide) (by decide)
private theorem q328 (s : Local) : p957 s → p1056 s → p1050 s → p357 s → p354 s → p750 s → False := s.e 5 6 7 0 4 (by decide) (by decide) (by decide) (by decide)
private theorem q329 (s : Local) : p957 s → p1056 s → p1051 s → p457 s → p454 s → p751 s → False := s.e 5 6 7 1 4 (by decide) (by decide) (by decide) (by decide)
private theorem q330 (s : Local) : p958 s → p1156 s → p1150 s → p358 s → p353 s → p650 s → False := s.e 5 6 8 0 3 (by decide) (by decide) (by decide) (by decide)
private theorem q331 (s : Local) : p958 s → p1156 s → p1150 s → p358 s → p354 s → p750 s → False := s.e 5 6 8 0 4 (by decide) (by decide) (by decide) (by decide)
private theorem q332 (s : Local) : p958 s → p1156 s → p1151 s → p458 s → p454 s → p751 s → False := s.e 5 6 8 1 4 (by decide) (by decide) (by decide) (by decide)
private theorem q333 (s : Local) : p958 s → p1156 s → p1152 s → p558 s → p554 s → p752 s → False := s.e 5 6 8 2 4 (by decide) (by decide) (by decide) (by decide)
private theorem q334 (s : Local) : p959 s → p1256 s → p1251 s → p459 s → p454 s → p751 s → False := s.e 5 6 9 1 4 (by decide) (by decide) (by decide) (by decide)
private theorem q335 (s : Local) : p959 s → p1256 s → p1252 s → p559 s → p554 s → p752 s → False := s.e 5 6 9 2 4 (by decide) (by decide) (by decide) (by decide)
private theorem q336 (s : Local) : p1058 s → p1157 s → p1159 s → p1258 s → p1250 s → p359 s → False := s.e 5 7 8 9 0 (by decide) (by decide) (by decide) (by decide)
private theorem q337 (s : Local) : p1058 s → p1157 s → p1159 s → p1258 s → p1251 s → p459 s → False := s.e 5 7 8 9 1 (by decide) (by decide) (by decide) (by decide)
private theorem q338 (s : Local) : p1059 s → p1257 s → p1252 s → p559 s → p554 s → p752 s → False := s.e 5 7 9 2 4 (by decide) (by decide) (by decide) (by decide)
private theorem q339 (s : Local) : p1050 s → p357 s → p352 s → p550 s → p554 s → p752 s → False := s.e 5 7 0 2 4 (by decide) (by decide) (by decide) (by decide)
private theorem q340 (s : Local) : p1179 s → p1278 s → p1271 s → p479 s → p476 s → p971 s → False := s.e 7 8 9 1 6 (by decide) (by decide) (by decide) (by decide)
private theorem q341 (s : Local) : p1280 s → p389 s → p381 s → p480 s → p486 s → p981 s → False := s.e 8 9 0 1 6 (by decide) (by decide) (by decide) (by decide)
private theorem q342 (s : Local) : ¬p321 s → ¬p6 s → False := g0 s 0 2 1
private theorem q343 (s : Local) : ¬p612 s → ¬p93 s → False := g0 s 3 1 2
private theorem q344 (s : Local) : ¬p612 s → p98 s → False := g3 s 3 1 2
private theorem q345 (s : Local) : ¬p430 s → ¬p39 s → False := g0 s 1 3 0
private theorem q346 (s : Local) : ¬p323 s → ¬p6 s → False := g0 s 0 2 3
private theorem q347 (s : Local) : ¬p432 s → ¬p39 s → False := g0 s 1 3 2
private theorem q348 (s : Local) : ¬p501 s → ¬p60 s → False := g0 s 2 0 1
private theorem q349 (s : Local) : ¬p501 s → p65 s → False := g3 s 2 0 1
private theorem q350 (s : Local) : ¬p712 s → ¬p123 s → False := g0 s 4 1 2
private theorem q351 (s : Local) : ¬p712 s → ¬p124 s → p126 s → False := gm s 4 1 2 1
private theorem q352 (s : Local) : ¬p712 s → p128 s → False := g3 s 4 1 2
private theorem q353 (s : Local) : ¬p440 s → ¬p42 s → False := g0 s 1 4 0
private theorem q354 (s : Local) : ¬p442 s → ¬p42 s → False := g0 s 1 4 2
private theorem q355 (s : Local) : ¬p812 s → ¬p155 s → p157 s → False := gm s 5 1 2 2
private theorem q356 (s : Local) : ¬p452 s → ¬p45 s → False := g0 s 1 5 2
private theorem q357 (s : Local) : ¬p912 s → ¬p185 s → p187 s → False := gm s 6 1 2 2
private theorem q358 (s : Local) : ¬p912 s → p188 s → False := g3 s 6 1 2
private theorem q359 (s : Local) : ¬p326 s → ¬p6 s → False := g0 s 0 2 6
private theorem q360 (s : Local) : ¬p462 s → ¬p48 s → False := g0 s 1 6 2
private theorem q361 (s : Local) : ¬p910 s → p182 s → False := g3 s 6 1 0
private theorem q362 (s : Local) : ¬p1012 s → ¬p215 s → p217 s → False := gm s 7 1 2 2
private theorem q363 (s : Local) : ¬p1012 s → p218 s → False := g3 s 7 1 2
private theorem q364 (s : Local) : ¬p327 s → ¬p8 s → p22 s → False := gm s 0 2 7 2
private theorem q365 (s : Local) : ¬p1010 s → ¬p214 s → p210 s → False := gm s 7 1 0 1
private theorem q366 (s : Local) : ¬p1010 s → ¬p215 s → p211 s → False := gm s 7 1 0 2
private theorem q367 (s : Local) : ¬p1010 s → p212 s → False := g3 s 7 1 0
private theorem q368 (s : Local) : ¬p1112 s → ¬p243 s → False := g0 s 8 1 2
private theorem q369 (s : Local) : ¬p1112 s → ¬p245 s → p247 s → False := gm s 8 1 2 2
private theorem q370 (s : Local) : ¬p1112 s → p248 s → False := g3 s 8 1 2
private theorem q371 (s : Local) : ¬p480 s → ¬p54 s → False := g0 s 1 8 0
private theorem q372 (s : Local) : ¬p328 s → ¬p6 s → False := g0 s 0 2 8
private theorem q373 (s : Local) : ¬p482 s → ¬p54 s → False := g0 s 1 8 2
private theorem q374 (s : Local) : ¬p1110 s → ¬p243 s → False := g0 s 8 1 0
private theorem q375 (s : Local) : ¬p1110 s → ¬p244 s → p240 s → False := gm s 8 1 0 1
private theorem q376 (s : Local) : ¬p1212 s → ¬p273 s → False := g0 s 9 1 2
private theorem q377 (s : Local) : ¬p1212 s → ¬p274 s → p276 s → False := gm s 9 1 2 1
private theorem q378 (s : Local) : ¬p1212 s → ¬p275 s → p277 s → False := gm s 9 1 2 2
private theorem q379 (s : Local) : ¬p490 s → ¬p57 s → False := g0 s 1 9 0
private theorem q380 (s : Local) : ¬p490 s → p32 s → False := g3 s 1 9 0
private theorem q381 (s : Local) : ¬p509 s → ¬p60 s → False := g0 s 2 0 9
private theorem q382 (s : Local) : ¬p329 s → ¬p6 s → False := g0 s 0 2 9
private theorem q383 (s : Local) : ¬p492 s → ¬p57 s → False := g0 s 1 9 2
private theorem q384 (s : Local) : ¬p1210 s → ¬p273 s → False := g0 s 9 1 0
private theorem q385 (s : Local) : ¬p331 s → ¬p9 s → False := g0 s 0 3 1
private theorem q386 (s : Local) : ¬p331 s → ¬p10 s → p3 s → False := gm s 0 3 1 1
private theorem q387 (s : Local) : ¬p713 s → ¬p123 s → False := g0 s 4 1 3
private theorem q388 (s : Local) : ¬p334 s → ¬p9 s → False := g0 s 0 3 4
private theorem q389 (s : Local) : ¬p334 s → ¬p11 s → p13 s → False := gm s 0 3 4 2
private theorem q390 (s : Local) : ¬p334 s → p14 s → False := g3 s 0 3 4
private theorem q391 (s : Local) : ¬p443 s → ¬p42 s → False := g0 s 1 4 3
private theorem q392 (s : Local) : ¬p443 s → ¬p43 s → p39 s → False := gm s 1 4 3 1
private theorem q393 (s : Local) : ¬p813 s → p161 s → False := g3 s 5 1 3
private theorem q394 (s : Local) : ¬p335 s → ¬p9 s → False := g0 s 0 3 5
private theorem q395 (s : Local) : ¬p335 s → ¬p10 s → p15 s → False := gm s 0 3 5 1
private theorem q396 (s : Local) : ¬p335 s → ¬p11 s → p16 s → False := gm s 0 3 5 2
private theorem q397 (s : Local) : ¬p453 s → ¬p45 s → False := g0 s 1 5 3
private theorem q398 (s : Local) : ¬p453 s → ¬p46 s → p39 s → False := gm s 1 5 3 1
private theorem q399 (s : Local) : ¬p453 s → ¬p47 s → p40 s → False := gm s 1 5 3 2
private theorem q400 (s : Local) : ¬p913 s → ¬p185 s → p190 s → False := gm s 6 1 3 2
private theorem q401 (s : Local) : ¬p913 s → p191 s → False := g3 s 6 1 3
private theorem q402 (s : Local) : ¬p336 s → ¬p9 s → False := g0 s 0 3 6
private theorem q403 (s : Local) : ¬p463 s → ¬p49 s → p39 s → False := gm s 1 6 3 1
private theorem q404 (s : Local) : ¬p1013 s → ¬p214 s → p219 s → False := gm s 7 1 3 1
private theorem q405 (s : Local) : ¬p1013 s → ¬p215 s → p220 s → False := gm s 7 1 3 2
private theorem q406 (s : Local) : ¬p1013 s → p221 s → False := g3 s 7 1 3
private theorem q407 (s : Local) : ¬p337 s → ¬p9 s → False := g0 s 0 3 7
private theorem q408 (s : Local) : ¬p473 s → ¬p52 s → p39 s → False := gm s 1 7 3 1
private theorem q409 (s : Local) : ¬p1113 s → ¬p243 s → False := g0 s 8 1 3
private theorem q410 (s : Local) : ¬p1113 s → ¬p244 s → p249 s → False := gm s 8 1 3 1
private theorem q411 (s : Local) : ¬p1113 s → ¬p245 s → p250 s → False := gm s 8 1 3 2
private theorem q412 (s : Local) : ¬p1113 s → p251 s → False := g3 s 8 1 3
private theorem q413 (s : Local) : ¬p608 s → ¬p92 s → p115 s → False := gm s 3 0 8 2
private theorem q414 (s : Local) : ¬p338 s → ¬p9 s → False := g0 s 0 3 8
private theorem q415 (s : Local) : ¬p338 s → ¬p10 s → p24 s → False := gm s 0 3 8 1
private theorem q416 (s : Local) : ¬p483 s → ¬p54 s → False := g0 s 1 8 3
private theorem q417 (s : Local) : ¬p483 s → ¬p55 s → p39 s → False := gm s 1 8 3 1
private theorem q418 (s : Local) : ¬p1213 s → ¬p273 s → False := g0 s 9 1 3
private theorem q419 (s : Local) : ¬p1213 s → ¬p274 s → p279 s → False := gm s 9 1 3 1
private theorem q420 (s : Local) : ¬p1213 s → ¬p275 s → p280 s → False := gm s 9 1 3 2
private theorem q421 (s : Local) : ¬p1213 s → p281 s → False := g3 s 9 1 3
private theorem q422 (s : Local) : ¬p339 s → ¬p9 s → False := g0 s 0 3 9
private theorem q423 (s : Local) : ¬p493 s → ¬p57 s → False := g0 s 1 9 3
private theorem q424 (s : Local) : ¬p493 s → ¬p58 s → p39 s → False := gm s 1 9 3 1
private theorem q425 (s : Local) : ¬p341 s → ¬p12 s → False := g0 s 0 4 1
private theorem q426 (s : Local) : ¬p345 s → ¬p14 s → p16 s → False := gm s 0 4 5 2
private theorem q427 (s : Local) : ¬p345 s → p17 s → False := g3 s 0 4 5
private theorem q428 (s : Local) : ¬p454 s → ¬p46 s → p42 s → False := gm s 1 5 4 1
private theorem q429 (s : Local) : ¬p454 s → ¬p47 s → p43 s → False := gm s 1 5 4 2
private theorem q430 (s : Local) : ¬p701 s → ¬p121 s → p123 s → False := gm s 4 0 1 1
private theorem q431 (s : Local) : ¬p701 s → p125 s → False := g3 s 4 0 1
private theorem q432 (s : Local) : ¬p914 s → ¬p184 s → p192 s → False := gm s 6 1 4 1
private theorem q433 (s : Local) : ¬p346 s → ¬p12 s → False := g0 s 0 4 6
private theorem q434 (s : Local) : ¬p346 s → p20 s → False := g3 s 0 4 6
private theorem q435 (s : Local) : ¬p464 s → ¬p49 s → p42 s → False := gm s 1 6 4 1
private theorem q436 (s : Local) : ¬p464 s → ¬p50 s → p43 s → False := gm s 1 6 4 2
private theorem q437 (s : Local) : ¬p464 s → p44 s → False := g3 s 1 6 4
private theorem q438 (s : Local) : ¬p1014 s → ¬p214 s → p222 s → False := gm s 7 1 4 1
private theorem q439 (s : Local) : ¬p1014 s → ¬p215 s → p223 s → False := gm s 7 1 4 2
private theorem q440 (s : Local) : ¬p347 s → p23 s → False := g3 s 0 4 7
private theorem q441 (s : Local) : ¬p474 s → p44 s → False := g3 s 1 7 4
private theorem q442 (s : Local) : ¬p1114 s → ¬p245 s → p253 s → False := gm s 8 1 4 2
private theorem q443 (s : Local) : ¬p1114 s → p254 s → False := g3 s 8 1 4
private theorem q444 (s : Local) : ¬p348 s → ¬p12 s → False := g0 s 0 4 8
private theorem q445 (s : Local) : ¬p1214 s → ¬p273 s → False := g0 s 9 1 4
private theorem q446 (s : Local) : ¬p349 s → ¬p12 s → False := g0 s 0 4 9
private theorem q447 (s : Local) : ¬p494 s → ¬p57 s → False := g0 s 1 9 4
private theorem q448 (s : Local) : ¬p351 s → ¬p15 s → False := g0 s 0 5 1
private theorem q449 (s : Local) : ¬p351 s → ¬p16 s → p3 s → False := gm s 0 5 1 1
private theorem q450 (s : Local) : ¬p915 s → ¬p183 s → False := g0 s 6 1 5
private theorem q451 (s : Local) : ¬p915 s → ¬p184 s → p195 s → False := gm s 6 1 5 1
private theorem q452 (s : Local) : ¬p915 s → ¬p185 s → p196 s → False := gm s 6 1 5 2
private theorem q453 (s : Local) : ¬p356 s → ¬p16 s → p18 s → False := gm s 0 5 6 1
private theorem q454 (s : Local) : ¬p356 s → ¬p17 s → p19 s → False := gm s 0 5 6 2
private theorem q455 (s : Local) : ¬p356 s → p20 s → False := g3 s 0 5 6
private theorem q456 (s : Local) : ¬p465 s → ¬p49 s → p45 s → False := gm s 1 6 5 1
private theorem q457 (s : Local) : ¬p465 s → ¬p50 s → p46 s → False := gm s 1 6 5 2
private theorem q458 (s : Local) : ¬p465 s → p47 s → False := g3 s 1 6 5
private theorem q459 (s : Local) : ¬p801 s → p155 s → False := g3 s 5 0 1
private theorem q460 (s : Local) : ¬p1015 s → ¬p214 s → p225 s → False := gm s 7 1 5 1
private theorem q461 (s : Local) : ¬p357 s → ¬p16 s → p21 s → False := gm s 0 5 7 1
private theorem q462 (s : Local) : ¬p475 s → ¬p52 s → p45 s → False := gm s 1 7 5 1
private theorem q463 (s : Local) : ¬p475 s → ¬p53 s → p46 s → False := gm s 1 7 5 2
private theorem q464 (s : Local) : ¬p475 s → p47 s → False := g3 s 1 7 5
private theorem q465 (s : Local) : ¬p1115 s → ¬p243 s → False := g0 s 8 1 5
private theorem q466 (s : Local) : ¬p1115 s → ¬p244 s → p255 s → False := gm s 8 1 5 1
private theorem q467 (s : Local) : ¬p1115 s → ¬p245 s → p256 s → False := gm s 8 1 5 2
private theorem q468 (s : Local) : ¬p358 s → ¬p16 s → p24 s → False := gm s 0 5 8 1
private theorem q469 (s : Local) : ¬p485 s → ¬p54 s → False := g0 s 1 8 5
private theorem q470 (s : Local) : ¬p485 s → ¬p55 s → p45 s → False := gm s 1 8 5 1
private theorem q471 (s : Local) : ¬p485 s → ¬p56 s → p46 s → False := gm s 1 8 5 2
private theorem q472 (s : Local) : ¬p485 s → p47 s → False := g3 s 1 8 5
private theorem q473 (s : Local) : ¬p1215 s → ¬p273 s → False := g0 s 9 1 5
private theorem q474 (s : Local) : ¬p359 s → ¬p15 s → False := g0 s 0 5 9
private theorem q475 (s : Local) : ¬p367 s → ¬p18 s → False := g0 s 0 6 7
private theorem q476 (s : Local) : ¬p367 s → ¬p20 s → p22 s → False := gm s 0 6 7 2
private theorem q477 (s : Local) : ¬p367 s → p23 s → False := g3 s 0 6 7
private theorem q478 (s : Local) : ¬p476 s → ¬p52 s → p48 s → False := gm s 1 7 6 1
private theorem q479 (s : Local) : ¬p476 s → ¬p53 s → p49 s → False := gm s 1 7 6 2
private theorem q480 (s : Local) : ¬p476 s → p50 s → False := g3 s 1 7 6
private theorem q481 (s : Local) : ¬p901 s → ¬p182 s → p184 s → False := gm s 6 0 1 2
private theorem q482 (s : Local) : ¬p901 s → p185 s → False := g3 s 6 0 1
private theorem q483 (s : Local) : ¬p1116 s → ¬p243 s → False := g0 s 8 1 6
private theorem q484 (s : Local) : ¬p1116 s → ¬p244 s → p258 s → False := gm s 8 1 6 1
private theorem q485 (s : Local) : ¬p908 s → ¬p180 s → False := g0 s 6 0 8
private theorem q486 (s : Local) : ¬p368 s → ¬p18 s → False := g0 s 0 6 8
private theorem q487 (s : Local) : ¬p368 s → ¬p20 s → p25 s → False := gm s 0 6 8 2
private theorem q488 (s : Local) : ¬p368 s → p26 s → False := g3 s 0 6 8
private theorem q489 (s : Local) : ¬p486 s → ¬p54 s → False := g0 s 1 8 6
private theorem q490 (s : Local) : ¬p486 s → ¬p56 s → p49 s → False := gm s 1 8 6 2
private theorem q491 (s : Local) : ¬p486 s → p50 s → False := g3 s 1 8 6
private theorem q492 (s : Local) : ¬p371 s → ¬p21 s → False := g0 s 0 7 1
private theorem q493 (s : Local) : ¬p1008 s → ¬p210 s → False := g0 s 7 0 8
private theorem q494 (s : Local) : ¬p378 s → ¬p21 s → False := g0 s 0 7 8
private theorem q495 (s : Local) : ¬p378 s → ¬p22 s → p24 s → False := gm s 0 7 8 1
private theorem q496 (s : Local) : ¬p378 s → ¬p23 s → p25 s → False := gm s 0 7 8 2
private theorem q497 (s : Local) : ¬p378 s → p26 s → False := g3 s 0 7 8
private theorem q498 (s : Local) : ¬p487 s → ¬p56 s → p52 s → False := gm s 1 8 7 2
private theorem q499 (s : Local) : ¬p487 s → p53 s → False := g3 s 1 8 7
private theorem q500 (s : Local) : ¬p1001 s → ¬p212 s → p214 s → False := gm s 7 0 1 2
private theorem q501 (s : Local) : ¬p1001 s → p215 s → False := g3 s 7 0 1
private theorem q502 (s : Local) : ¬p1217 s → ¬p273 s → False := g0 s 9 1 7
private theorem q503 (s : Local) : ¬p1009 s → ¬p211 s → p237 s → False := gm s 7 0 9 1
private theorem q504 (s : Local) : ¬p379 s → ¬p21 s → False := g0 s 0 7 9
private theorem q505 (s : Local) : ¬p381 s → ¬p24 s → False := g0 s 0 8 1
private theorem q506 (s : Local) : ¬p1218 s → ¬p273 s → False := g0 s 9 1 8
private theorem q507 (s : Local) : ¬p1109 s → ¬p240 s → False := g0 s 8 0 9
private theorem q508 (s : Local) : ¬p389 s → ¬p24 s → False := g0 s 0 8 9
private theorem q509 (s : Local) : ¬p498 s → ¬p58 s → p54 s → False := gm s 1 9 8 1
private theorem q510 (s : Local) : ¬p498 s → ¬p59 s → p55 s → False := gm s 1 9 8 2
private theorem q511 (s : Local) : ¬p498 s → p56 s → False := g3 s 1 9 8
private theorem q512 (s : Local) : ¬p1101 s → ¬p240 s → False := g0 s 8 0 1
private theorem q513 (s : Local) : ¬p1101 s → ¬p241 s → p243 s → False := gm s 8 0 1 1
private theorem q514 (s : Local) : ¬p332 s → ¬p9 s → False := g0 s 0 3 2
private theorem q515 (s : Local) : ¬p332 s → ¬p10 s → p6 s → False := gm s 0 3 2 1
private theorem q516 (s : Local) : ¬p332 s → p8 s → False := g3 s 0 3 2
private theorem q517 (s : Local) : ¬p723 s → ¬p126 s → False := g0 s 4 2 3
private theorem q518 (s : Local) : ¬p723 s → ¬p128 s → p130 s → False := gm s 4 2 3 2
private theorem q519 (s : Local) : ¬p723 s → p131 s → False := g3 s 4 2 3
private theorem q520 (s : Local) : ¬p543 s → ¬p72 s → False := g0 s 2 4 3
private theorem q521 (s : Local) : ¬p823 s → ¬p157 s → p159 s → False := gm s 5 2 3 1
private theorem q522 (s : Local) : ¬p550 s → ¬p76 s → p60 s → False := gm s 2 5 0 1
private theorem q523 (s : Local) : ¬p553 s → ¬p75 s → False := g0 s 2 5 3
private theorem q524 (s : Local) : ¬p553 s → ¬p76 s → p69 s → False := gm s 2 5 3 1
private theorem q525 (s : Local) : ¬p923 s → ¬p187 s → p189 s → False := gm s 6 2 3 1
private theorem q526 (s : Local) : ¬p923 s → ¬p188 s → p190 s → False := gm s 6 2 3 2
private theorem q527 (s : Local) : ¬p923 s → p191 s → False := g3 s 6 2 3
private theorem q528 (s : Local) : ¬p1023 s → ¬p217 s → p219 s → False := gm s 7 2 3 1
private theorem q529 (s : Local) : ¬p1023 s → ¬p218 s → p220 s → False := gm s 7 2 3 2
private theorem q530 (s : Local) : ¬p1023 s → p221 s → False := g3 s 7 2 3
private theorem q531 (s : Local) : ¬p1020 s → ¬p218 s → p211 s → False := gm s 7 2 0 2
private theorem q532 (s : Local) : ¬p1020 s → p212 s → False := g3 s 7 2 0
private theorem q533 (s : Local) : ¬p1123 s → ¬p247 s → p249 s → False := gm s 8 2 3 1
private theorem q534 (s : Local) : ¬p1123 s → ¬p248 s → p250 s → False := gm s 8 2 3 2
private theorem q535 (s : Local) : ¬p1123 s → p251 s → False := g3 s 8 2 3
private theorem q536 (s : Local) : ¬p1120 s → ¬p246 s → False := g0 s 8 2 0
private theorem q537 (s : Local) : ¬p1120 s → ¬p247 s → p240 s → False := gm s 8 2 0 1
private theorem q538 (s : Local) : ¬p1120 s → ¬p248 s → p241 s → False := gm s 8 2 0 2
private theorem q539 (s : Local) : ¬p1223 s → ¬p276 s → False := g0 s 9 2 3
private theorem q540 (s : Local) : ¬p1223 s → ¬p277 s → p279 s → False := gm s 9 2 3 1
private theorem q541 (s : Local) : ¬p1223 s → ¬p278 s → p280 s → False := gm s 9 2 3 2
private theorem q542 (s : Local) : ¬p1223 s → p281 s → False := g3 s 9 2 3
private theorem q543 (s : Local) : ¬p593 s → ¬p87 s → False := g0 s 2 9 3
private theorem q544 (s : Local) : ¬p1220 s → ¬p277 s → p270 s → False := gm s 9 2 0 1
private theorem q545 (s : Local) : ¬p342 s → ¬p12 s → False := g0 s 0 4 2
private theorem q546 (s : Local) : ¬p342 s → ¬p13 s → p6 s → False := gm s 0 4 2 1
private theorem q547 (s : Local) : ¬p342 s → p8 s → False := g3 s 0 4 2
private theorem q548 (s : Local) : ¬p554 s → ¬p75 s → False := g0 s 2 5 4
private theorem q549 (s : Local) : ¬p554 s → ¬p76 s → p72 s → False := gm s 2 5 4 1
private theorem q550 (s : Local) : ¬p554 s → ¬p77 s → p73 s → False := gm s 2 5 4 2
private theorem q551 (s : Local) : ¬p924 s → ¬p187 s → p192 s → False := gm s 6 2 4 1
private theorem q552 (s : Local) : ¬p924 s → ¬p188 s → p193 s → False := gm s 6 2 4 2
private theorem q553 (s : Local) : ¬p924 s → p194 s → False := g3 s 6 2 4
private theorem q554 (s : Local) : ¬p564 s → ¬p79 s → p72 s → False := gm s 2 6 4 1
private theorem q555 (s : Local) : ¬p1024 s → ¬p217 s → p222 s → False := gm s 7 2 4 1
private theorem q556 (s : Local) : ¬p1024 s → ¬p218 s → p223 s → False := gm s 7 2 4 2
private theorem q557 (s : Local) : ¬p1024 s → p224 s → False := g3 s 7 2 4
private theorem q558 (s : Local) : ¬p1124 s → ¬p248 s → p253 s → False := gm s 8 2 4 2
private theorem q559 (s : Local) : ¬p1124 s → p254 s → False := g3 s 8 2 4
private theorem q560 (s : Local) : ¬p1224 s → ¬p276 s → False := g0 s 9 2 4
private theorem q561 (s : Local) : ¬p1224 s → ¬p277 s → p282 s → False := gm s 9 2 4 1
private theorem q562 (s : Local) : ¬p1224 s → ¬p278 s → p283 s → False := gm s 9 2 4 2
private theorem q563 (s : Local) : ¬p594 s → ¬p88 s → p72 s → False := gm s 2 9 4 1
private theorem q564 (s : Local) : ¬p352 s → ¬p16 s → p6 s → False := gm s 0 5 2 1
private theorem q565 (s : Local) : ¬p925 s → ¬p187 s → p195 s → False := gm s 6 2 5 1
private theorem q566 (s : Local) : ¬p565 s → ¬p78 s → False := g0 s 2 6 5
private theorem q567 (s : Local) : ¬p565 s → ¬p79 s → p75 s → False := gm s 2 6 5 1
private theorem q568 (s : Local) : ¬p565 s → ¬p80 s → p76 s → False := gm s 2 6 5 2
private theorem q569 (s : Local) : ¬p565 s → p77 s → False := g3 s 2 6 5
private theorem q570 (s : Local) : ¬p1025 s → ¬p217 s → p225 s → False := gm s 7 2 5 1
private theorem q571 (s : Local) : ¬p575 s → ¬p82 s → p75 s → False := gm s 2 7 5 1
private theorem q572 (s : Local) : ¬p1125 s → ¬p247 s → p255 s → False := gm s 8 2 5 1
private theorem q573 (s : Local) : ¬p1125 s → ¬p248 s → p256 s → False := gm s 8 2 5 2
private theorem q574 (s : Local) : ¬p1125 s → p257 s → False := g3 s 8 2 5
private theorem q575 (s : Local) : ¬p585 s → ¬p86 s → p76 s → False := gm s 2 8 5 2
private theorem q576 (s : Local) : ¬p1225 s → ¬p277 s → p285 s → False := gm s 9 2 5 1
private theorem q577 (s : Local) : ¬p1225 s → ¬p278 s → p286 s → False := gm s 9 2 5 2
private theorem q578 (s : Local) : ¬p1225 s → p287 s → False := g3 s 9 2 5
private theorem q579 (s : Local) : ¬p595 s → ¬p88 s → p75 s → False := gm s 2 9 5 1
private theorem q580 (s : Local) : ¬p362 s → ¬p18 s → False := g0 s 0 6 2
private theorem q581 (s : Local) : ¬p576 s → ¬p83 s → p79 s → False := gm s 2 7 6 2
private theorem q582 (s : Local) : ¬p576 s → p80 s → False := g3 s 2 7 6
private theorem q583 (s : Local) : ¬p902 s → p188 s → False := g3 s 6 0 2
private theorem q584 (s : Local) : ¬p1126 s → ¬p246 s → False := g0 s 8 2 6
private theorem q585 (s : Local) : ¬p1126 s → ¬p247 s → p258 s → False := gm s 8 2 6 1
private theorem q586 (s : Local) : ¬p1126 s → p260 s → False := g3 s 8 2 6
private theorem q587 (s : Local) : ¬p586 s → ¬p85 s → p78 s → False := gm s 2 8 6 1
private theorem q588 (s : Local) : ¬p586 s → ¬p86 s → p79 s → False := gm s 2 8 6 2
private theorem q589 (s : Local) : ¬p586 s → p80 s → False := g3 s 2 8 6
private theorem q590 (s : Local) : ¬p1226 s → ¬p277 s → p288 s → False := gm s 9 2 6 1
private theorem q591 (s : Local) : ¬p372 s → ¬p21 s → False := g0 s 0 7 2
private theorem q592 (s : Local) : ¬p587 s → p83 s → False := g3 s 2 8 7
private theorem q593 (s : Local) : ¬p1002 s → ¬p212 s → p217 s → False := gm s 7 0 2 2
private theorem q594 (s : Local) : ¬p1002 s → p218 s → False := g3 s 7 0 2
private theorem q595 (s : Local) : ¬p1227 s → ¬p277 s → p291 s → False := gm s 9 2 7 1
private theorem q596 (s : Local) : ¬p1227 s → ¬p278 s → p292 s → False := gm s 9 2 7 2
private theorem q597 (s : Local) : ¬p382 s → ¬p24 s → False := g0 s 0 8 2
private theorem q598 (s : Local) : ¬p1228 s → ¬p276 s → False := g0 s 9 2 8
private theorem q599 (s : Local) : ¬p598 s → p86 s → False := g3 s 2 9 8
private theorem q600 (s : Local) : ¬p1102 s → ¬p240 s → False := g0 s 8 0 2
private theorem q601 (s : Local) : ¬p343 s → ¬p12 s → False := g0 s 0 4 3
private theorem q602 (s : Local) : ¬p343 s → ¬p14 s → p10 s → False := gm s 0 4 3 2
private theorem q603 (s : Local) : ¬p343 s → p11 s → False := g3 s 0 4 3
private theorem q604 (s : Local) : ¬p834 s → ¬p159 s → False := g0 s 5 3 4
private theorem q605 (s : Local) : ¬p834 s → ¬p161 s → p163 s → False := gm s 5 3 4 2
private theorem q606 (s : Local) : ¬p650 s → ¬p105 s → False := g0 s 3 5 0
private theorem q607 (s : Local) : ¬p654 s → ¬p105 s → False := g0 s 3 5 4
private theorem q608 (s : Local) : ¬p654 s → ¬p107 s → p103 s → False := gm s 3 5 4 2
private theorem q609 (s : Local) : ¬p703 s → ¬p120 s → False := g0 s 4 0 3
private theorem q610 (s : Local) : ¬p934 s → ¬p190 s → p192 s → False := gm s 6 3 4 1
private theorem q611 (s : Local) : ¬p934 s → ¬p191 s → p193 s → False := gm s 6 3 4 2
private theorem q612 (s : Local) : ¬p934 s → p194 s → False := g3 s 6 3 4
private theorem q613 (s : Local) : ¬p1034 s → ¬p220 s → p222 s → False := gm s 7 3 4 1
private theorem q614 (s : Local) : ¬p1034 s → ¬p221 s → p223 s → False := gm s 7 3 4 2
private theorem q615 (s : Local) : ¬p1034 s → p224 s → False := g3 s 7 3 4
private theorem q616 (s : Local) : ¬p1030 s → ¬p220 s → p210 s → False := gm s 7 3 0 1
private theorem q617 (s : Local) : ¬p1134 s → ¬p251 s → p253 s → False := gm s 8 3 4 2
private theorem q618 (s : Local) : ¬p1134 s → p254 s → False := g3 s 8 3 4
private theorem q619 (s : Local) : ¬p1130 s → ¬p250 s → p240 s → False := gm s 8 3 0 1
private theorem q620 (s : Local) : ¬p1130 s → ¬p251 s → p241 s → False := gm s 8 3 0 2
private theorem q621 (s : Local) : ¬p1234 s → ¬p279 s → False := g0 s 9 3 4
private theorem q622 (s : Local) : ¬p1234 s → ¬p281 s → p283 s → False := gm s 9 3 4 2
private theorem q623 (s : Local) : ¬p1234 s → p284 s → False := g3 s 9 3 4
private theorem q624 (s : Local) : ¬p690 s → p92 s → False := g3 s 3 9 0
private theorem q625 (s : Local) : ¬p1230 s → ¬p279 s → False := g0 s 9 3 0
private theorem q626 (s : Local) : ¬p353 s → ¬p15 s → False := g0 s 0 5 3
private theorem q627 (s : Local) : ¬p353 s → ¬p16 s → p9 s → False := gm s 0 5 3 1
private theorem q628 (s : Local) : ¬p353 s → ¬p17 s → p10 s → False := gm s 0 5 3 2
private theorem q629 (s : Local) : ¬p935 s → ¬p189 s → False := g0 s 6 3 5
private theorem q630 (s : Local) : ¬p935 s → ¬p190 s → p195 s → False := gm s 6 3 5 1
private theorem q631 (s : Local) : ¬p935 s → ¬p191 s → p196 s → False := gm s 6 3 5 2
private theorem q632 (s : Local) : ¬p665 s → ¬p108 s → False := g0 s 3 6 5
private theorem q633 (s : Local) : ¬p665 s → ¬p109 s → p105 s → False := gm s 3 6 5 1
private theorem q634 (s : Local) : ¬p665 s → p107 s → False := g3 s 3 6 5
private theorem q635 (s : Local) : ¬p1035 s → ¬p219 s → False := g0 s 7 3 5
private theorem q636 (s : Local) : ¬p1035 s → ¬p220 s → p225 s → False := gm s 7 3 5 1
private theorem q637 (s : Local) : ¬p1035 s → ¬p221 s → p226 s → False := gm s 7 3 5 2
private theorem q638 (s : Local) : ¬p675 s → ¬p111 s → False := g0 s 3 7 5
private theorem q639 (s : Local) : ¬p675 s → p107 s → False := g3 s 3 7 5
private theorem q640 (s : Local) : ¬p1135 s → ¬p249 s → False := g0 s 8 3 5
private theorem q641 (s : Local) : ¬p1135 s → ¬p250 s → p255 s → False := gm s 8 3 5 1
private theorem q642 (s : Local) : ¬p1135 s → ¬p251 s → p256 s → False := gm s 8 3 5 2
private theorem q643 (s : Local) : ¬p685 s → ¬p115 s → p105 s → False := gm s 3 8 5 1
private theorem q644 (s : Local) : ¬p1235 s → ¬p280 s → p285 s → False := gm s 9 3 5 1
private theorem q645 (s : Local) : ¬p1235 s → ¬p281 s → p286 s → False := gm s 9 3 5 2
private theorem q646 (s : Local) : ¬p1235 s → p287 s → False := g3 s 9 3 5
private theorem q647 (s : Local) : ¬p363 s → ¬p19 s → p9 s → False := gm s 0 6 3 1
private theorem q648 (s : Local) : ¬p363 s → ¬p20 s → p10 s → False := gm s 0 6 3 2
private theorem q649 (s : Local) : ¬p363 s → p11 s → False := g3 s 0 6 3
private theorem q650 (s : Local) : ¬p676 s → ¬p112 s → p108 s → False := gm s 3 7 6 1
private theorem q651 (s : Local) : ¬p676 s → ¬p113 s → p109 s → False := gm s 3 7 6 2
private theorem q652 (s : Local) : ¬p903 s → ¬p182 s → p190 s → False := gm s 6 0 3 2
private theorem q653 (s : Local) : ¬p1136 s → ¬p250 s → p258 s → False := gm s 8 3 6 1
private theorem q654 (s : Local) : ¬p1136 s → ¬p251 s → p259 s → False := gm s 8 3 6 2
private theorem q655 (s : Local) : ¬p1136 s → p260 s → False := g3 s 8 3 6
private theorem q656 (s : Local) : ¬p1236 s → ¬p280 s → p288 s → False := gm s 9 3 6 1
private theorem q657 (s : Local) : ¬p1236 s → p290 s → False := g3 s 9 3 6
private theorem q658 (s : Local) : ¬p373 s → ¬p21 s → False := g0 s 0 7 3
private theorem q659 (s : Local) : ¬p1137 s → ¬p249 s → False := g0 s 8 3 7
private theorem q660 (s : Local) : ¬p687 s → p113 s → False := g3 s 3 8 7
private theorem q661 (s : Local) : ¬p1003 s → ¬p211 s → p219 s → False := gm s 7 0 3 1
private theorem q662 (s : Local) : ¬p1003 s → ¬p212 s → p220 s → False := gm s 7 0 3 2
private theorem q663 (s : Local) : ¬p1237 s → ¬p280 s → p291 s → False := gm s 9 3 7 1
private theorem q664 (s : Local) : ¬p383 s → ¬p24 s → False := g0 s 0 8 3
private theorem q665 (s : Local) : ¬p1238 s → ¬p279 s → False := g0 s 9 3 8
private theorem q666 (s : Local) : ¬p1103 s → ¬p240 s → False := g0 s 8 0 3
private theorem q667 (s : Local) : ¬p354 s → ¬p15 s → False := g0 s 0 5 4
private theorem q668 (s : Local) : ¬p354 s → ¬p16 s → p12 s → False := gm s 0 5 4 1
private theorem q669 (s : Local) : ¬p945 s → ¬p192 s → False := g0 s 6 4 5
private theorem q670 (s : Local) : ¬p945 s → ¬p193 s → p195 s → False := gm s 6 4 5 1
private theorem q671 (s : Local) : ¬p945 s → ¬p194 s → p196 s → False := gm s 6 4 5 2
private theorem q672 (s : Local) : ¬p765 s → ¬p138 s → False := g0 s 4 6 5
private theorem q673 (s : Local) : ¬p765 s → ¬p140 s → p136 s → False := gm s 4 6 5 2
private theorem q674 (s : Local) : ¬p765 s → p137 s → False := g3 s 4 6 5
private theorem q675 (s : Local) : ¬p1045 s → ¬p222 s → False := g0 s 7 4 5
private theorem q676 (s : Local) : ¬p1045 s → ¬p223 s → p225 s → False := gm s 7 4 5 1
private theorem q677 (s : Local) : ¬p1045 s → ¬p224 s → p226 s → False := gm s 7 4 5 2
private theorem q678 (s : Local) : ¬p775 s → ¬p141 s → False := g0 s 4 7 5
private theorem q679 (s : Local) : ¬p775 s → ¬p143 s → p136 s → False := gm s 4 7 5 2
private theorem q680 (s : Local) : ¬p1145 s → ¬p252 s → False := g0 s 8 4 5
private theorem q681 (s : Local) : ¬p1145 s → ¬p253 s → p255 s → False := gm s 8 4 5 1
private theorem q682 (s : Local) : ¬p1145 s → ¬p254 s → p256 s → False := gm s 8 4 5 2
private theorem q683 (s : Local) : ¬p1145 s → p257 s → False := g3 s 8 4 5
private theorem q684 (s : Local) : ¬p785 s → ¬p144 s → False := g0 s 4 8 5
private theorem q685 (s : Local) : ¬p785 s → ¬p146 s → p136 s → False := gm s 4 8 5 2
private theorem q686 (s : Local) : ¬p785 s → p137 s → False := g3 s 4 8 5
private theorem q687 (s : Local) : ¬p1245 s → ¬p282 s → False := g0 s 9 4 5
private theorem q688 (s : Local) : ¬p1245 s → ¬p284 s → p286 s → False := gm s 9 4 5 2
private theorem q689 (s : Local) : ¬p1245 s → p287 s → False := g3 s 9 4 5
private theorem q690 (s : Local) : ¬p1240 s → ¬p282 s → False := g0 s 9 4 0
private theorem q691 (s : Local) : ¬p364 s → ¬p18 s → False := g0 s 0 6 4
private theorem q692 (s : Local) : ¬p364 s → p14 s → False := g3 s 0 6 4
private theorem q693 (s : Local) : ¬p776 s → ¬p142 s → p138 s → False := gm s 4 7 6 1
private theorem q694 (s : Local) : ¬p776 s → p140 s → False := g3 s 4 7 6
private theorem q695 (s : Local) : ¬p1146 s → ¬p253 s → p258 s → False := gm s 8 4 6 1
private theorem q696 (s : Local) : ¬p1146 s → ¬p254 s → p259 s → False := gm s 8 4 6 2
private theorem q697 (s : Local) : ¬p1146 s → p260 s → False := g3 s 8 4 6
private theorem q698 (s : Local) : ¬p786 s → ¬p145 s → p138 s → False := gm s 4 8 6 1
private theorem q699 (s : Local) : ¬p786 s → p140 s → False := g3 s 4 8 6
private theorem q700 (s : Local) : ¬p1246 s → ¬p283 s → p288 s → False := gm s 9 4 6 1
private theorem q701 (s : Local) : ¬p1246 s → ¬p284 s → p289 s → False := gm s 9 4 6 2
private theorem q702 (s : Local) : ¬p1246 s → p290 s → False := g3 s 9 4 6
private theorem q703 (s : Local) : ¬p787 s → ¬p145 s → p141 s → False := gm s 4 8 7 1
private theorem q704 (s : Local) : ¬p787 s → p143 s → False := g3 s 4 8 7
private theorem q705 (s : Local) : ¬p798 s → p146 s → False := g3 s 4 9 8
private theorem q706 (s : Local) : ¬p365 s → ¬p20 s → p16 s → False := gm s 0 6 5 2
private theorem q707 (s : Local) : ¬p1056 s → ¬p225 s → False := g0 s 7 5 6
private theorem q708 (s : Local) : ¬p1056 s → ¬p226 s → p228 s → False := gm s 7 5 6 1
private theorem q709 (s : Local) : ¬p1050 s → ¬p225 s → False := g0 s 7 5 0
private theorem q710 (s : Local) : ¬p1050 s → ¬p226 s → p210 s → False := gm s 7 5 0 1
private theorem q711 (s : Local) : ¬p1156 s → ¬p255 s → False := g0 s 8 5 6
private theorem q712 (s : Local) : ¬p1156 s → ¬p256 s → p258 s → False := gm s 8 5 6 1
private theorem q713 (s : Local) : ¬p1156 s → ¬p257 s → p259 s → False := gm s 8 5 6 2
private theorem q714 (s : Local) : ¬p1150 s → ¬p255 s → False := g0 s 8 5 0
private theorem q715 (s : Local) : ¬p1150 s → ¬p256 s → p240 s → False := gm s 8 5 0 1
private theorem q716 (s : Local) : ¬p1256 s → ¬p286 s → p288 s → False := gm s 9 5 6 1
private theorem q717 (s : Local) : ¬p1256 s → ¬p287 s → p289 s → False := gm s 9 5 6 2
private theorem q718 (s : Local) : ¬p1250 s → ¬p285 s → False := g0 s 9 5 0
private theorem q719 (s : Local) : ¬p375 s → ¬p23 s → p16 s → False := gm s 0 7 5 2
private theorem q720 (s : Local) : ¬p1157 s → ¬p255 s → False := g0 s 8 5 7
private theorem q721 (s : Local) : ¬p1005 s → ¬p210 s → False := g0 s 7 0 5
private theorem q722 (s : Local) : ¬p1005 s → ¬p211 s → p225 s → False := gm s 7 0 5 1
private theorem q723 (s : Local) : ¬p1257 s → ¬p285 s → False := g0 s 9 5 7
private theorem q724 (s : Local) : ¬p1257 s → ¬p286 s → p291 s → False := gm s 9 5 7 1
private theorem q725 (s : Local) : ¬p1257 s → ¬p287 s → p292 s → False := gm s 9 5 7 2
private theorem q726 (s : Local) : ¬p385 s → ¬p25 s → p15 s → False := gm s 0 8 5 1
private theorem q727 (s : Local) : ¬p385 s → ¬p26 s → p16 s → False := gm s 0 8 5 2
private theorem q728 (s : Local) : ¬p1258 s → ¬p285 s → False := g0 s 9 5 8
private theorem q729 (s : Local) : ¬p1258 s → ¬p286 s → p294 s → False := gm s 9 5 8 1
private theorem q730 (s : Local) : ¬p376 s → ¬p21 s → False := g0 s 0 7 6
private theorem q731 (s : Local) : ¬p376 s → ¬p22 s → p18 s → False := gm s 0 7 6 1
private theorem q732 (s : Local) : ¬p376 s → ¬p23 s → p19 s → False := gm s 0 7 6 2
private theorem q733 (s : Local) : ¬p376 s → p20 s → False := g3 s 0 7 6
private theorem q734 (s : Local) : ¬p1167 s → ¬p258 s → False := g0 s 8 6 7
private theorem q735 (s : Local) : ¬p1167 s → ¬p259 s → p261 s → False := gm s 8 6 7 1
private theorem q736 (s : Local) : ¬p987 s → ¬p204 s → False := g0 s 6 8 7
private theorem q737 (s : Local) : ¬p987 s → p203 s → False := g3 s 6 8 7
private theorem q738 (s : Local) : ¬p1160 s → ¬p258 s → False := g0 s 8 6 0
private theorem q739 (s : Local) : ¬p1006 s → ¬p210 s → False := g0 s 7 0 6
private theorem q740 (s : Local) : ¬p1267 s → ¬p288 s → False := g0 s 9 6 7
private theorem q741 (s : Local) : ¬p1267 s → ¬p289 s → p291 s → False := gm s 9 6 7 1
private theorem q742 (s : Local) : ¬p1267 s → p293 s → False := g3 s 9 6 7
private theorem q743 (s : Local) : ¬p990 s → ¬p208 s → p180 s → False := gm s 6 9 0 1
private theorem q744 (s : Local) : ¬p990 s → p182 s → False := g3 s 6 9 0
private theorem q745 (s : Local) : ¬p997 s → ¬p207 s → False := g0 s 6 9 7
private theorem q746 (s : Local) : ¬p1260 s → ¬p288 s → False := g0 s 9 6 0
private theorem q747 (s : Local) : ¬p1268 s → ¬p288 s → False := g0 s 9 6 8
private theorem q748 (s : Local) : ¬p998 s → ¬p207 s → False := g0 s 6 9 8
private theorem q749 (s : Local) : ¬p1106 s → ¬p240 s → False := g0 s 8 0 6
private theorem q750 (s : Local) : ¬p1106 s → ¬p241 s → p258 s → False := gm s 8 0 6 1
private theorem q751 (s : Local) : ¬p387 s → ¬p24 s → False := g0 s 0 8 7
private theorem q752 (s : Local) : ¬p1278 s → ¬p291 s → False := g0 s 9 7 8
private theorem q753 (s : Local) : ¬p1090 s → ¬p237 s → False := g0 s 7 9 0
private theorem q754 (s : Local) : ¬p1090 s → ¬p238 s → p210 s → False := gm s 7 9 0 1
private theorem q755 (s : Local) : ¬p1090 s → ¬p239 s → p211 s → False := gm s 7 9 0 2
private theorem q756 (s : Local) : ¬p1098 s → ¬p237 s → False := g0 s 7 9 8
private theorem q757 (s : Local) : ¬p1270 s → ¬p291 s → False := g0 s 9 7 0
private theorem q758 (s : Local) : ¬p1107 s → ¬p240 s → False := g0 s 8 0 7
private theorem q759 (s : Local) : ¬p541 s → ¬p72 s → False := g0 s 2 4 1
private theorem q760 (s : Local) : ¬p434 s → ¬p39 s → False := g0 s 1 3 4
private theorem q761 (s : Local) : ¬p435 s → ¬p39 s → False := g0 s 1 3 5
private theorem q762 (s : Local) : ¬p921 s → ¬p188 s → p184 s → False := gm s 6 2 1 2
private theorem q763 (s : Local) : ¬p921 s → p185 s → False := g3 s 6 2 1
private theorem q764 (s : Local) : ¬p437 s → ¬p39 s → False := g0 s 1 3 7
private theorem q765 (s : Local) : ¬p1021 s → ¬p218 s → p214 s → False := gm s 7 2 1 2
private theorem q766 (s : Local) : ¬p1021 s → p215 s → False := g3 s 7 2 1
private theorem q767 (s : Local) : ¬p1121 s → ¬p247 s → p243 s → False := gm s 8 2 1 1
private theorem q768 (s : Local) : ¬p1121 s → ¬p248 s → p244 s → False := gm s 8 2 1 2
private theorem q769 (s : Local) : ¬p1121 s → p245 s → False := g3 s 8 2 1
private theorem q770 (s : Local) : ¬p439 s → ¬p39 s → False := g0 s 1 3 9
private theorem q771 (s : Local) : ¬p439 s → ¬p40 s → p57 s → False := gm s 1 3 9 1
private theorem q772 (s : Local) : ¬p1221 s → ¬p276 s → False := g0 s 9 2 1
private theorem q773 (s : Local) : ¬p1221 s → ¬p277 s → p273 s → False := gm s 9 2 1 1
private theorem q774 (s : Local) : ¬p1221 s → ¬p278 s → p274 s → False := gm s 9 2 1 2
private theorem q775 (s : Local) : ¬p1221 s → p275 s → False := g3 s 9 2 1
private theorem q776 (s : Local) : ¬p715 s → ¬p123 s → False := g0 s 4 1 5
private theorem q777 (s : Local) : ¬p445 s → ¬p43 s → p45 s → False := gm s 1 4 5 1
private theorem q778 (s : Local) : ¬p445 s → ¬p44 s → p46 s → False := gm s 1 4 5 2
private theorem q779 (s : Local) : ¬p446 s → ¬p44 s → p49 s → False := gm s 1 4 6 2
private theorem q780 (s : Local) : ¬p718 s → ¬p125 s → p145 s → False := gm s 4 1 8 2
private theorem q781 (s : Local) : ¬p448 s → ¬p43 s → p54 s → False := gm s 1 4 8 1
private theorem q782 (s : Local) : ¬p456 s → ¬p47 s → p49 s → False := gm s 1 5 6 2
private theorem q783 (s : Local) : ¬p457 s → ¬p46 s → p51 s → False := gm s 1 5 7 1
private theorem q784 (s : Local) : ¬p458 s → ¬p46 s → p54 s → False := gm s 1 5 8 1
private theorem q785 (s : Local) : ¬p459 s → ¬p45 s → False := g0 s 1 5 9
private theorem q786 (s : Local) : ¬p459 s → ¬p46 s → p57 s → False := gm s 1 5 9 1
private theorem q787 (s : Local) : ¬p459 s → ¬p47 s → p58 s → False := gm s 1 5 9 2
private theorem q788 (s : Local) : ¬p467 s → p53 s → False := g3 s 1 6 7
private theorem q789 (s : Local) : ¬p468 s → ¬p50 s → p55 s → False := gm s 1 6 8 2
private theorem q790 (s : Local) : ¬p468 s → p56 s → False := g3 s 1 6 8
private theorem q791 (s : Local) : ¬p919 s → p209 s → False := g3 s 6 1 9
private theorem q792 (s : Local) : ¬p478 s → p56 s → False := g3 s 1 7 8
private theorem q793 (s : Local) : ¬p1019 s → p239 s → False := g3 s 7 1 9
private theorem q794 (s : Local) : ¬p1119 s → ¬p243 s → False := g0 s 8 1 9
private theorem q795 (s : Local) : ¬p489 s → ¬p54 s → False := g0 s 1 8 9
private theorem q796 (s : Local) : ¬p489 s → ¬p56 s → p58 s → False := gm s 1 8 9 2
private theorem q797 (s : Local) : ¬p651 s → ¬p105 s → False := g0 s 3 5 1
private theorem q798 (s : Local) : ¬p1031 s → ¬p221 s → p214 s → False := gm s 7 3 1 2
private theorem q799 (s : Local) : ¬p1031 s → p215 s → False := g3 s 7 3 1
private theorem q800 (s : Local) : ¬p1131 s → ¬p250 s → p243 s → False := gm s 8 3 1 1
private theorem q801 (s : Local) : ¬p1131 s → ¬p251 s → p244 s → False := gm s 8 3 1 2
private theorem q802 (s : Local) : ¬p1131 s → p245 s → False := g3 s 8 3 1
private theorem q803 (s : Local) : ¬p1231 s → ¬p280 s → p273 s → False := gm s 9 3 1 1
private theorem q804 (s : Local) : ¬p1231 s → ¬p281 s → p274 s → False := gm s 9 3 1 2
private theorem q805 (s : Local) : ¬p1231 s → p275 s → False := g3 s 9 3 1
private theorem q806 (s : Local) : ¬p1141 s → ¬p253 s → p243 s → False := gm s 8 4 1 1
private theorem q807 (s : Local) : ¬p1141 s → ¬p254 s → p244 s → False := gm s 8 4 1 2
private theorem q808 (s : Local) : ¬p1241 s → ¬p283 s → p273 s → False := gm s 9 4 1 1
private theorem q809 (s : Local) : ¬p1241 s → p275 s → False := g3 s 9 4 1
private theorem q810 (s : Local) : ¬p1051 s → ¬p225 s → False := g0 s 7 5 1
private theorem q811 (s : Local) : ¬p1151 s → ¬p255 s → False := g0 s 8 5 1
private theorem q812 (s : Local) : ¬p1151 s → ¬p256 s → p243 s → False := gm s 8 5 1 1
private theorem q813 (s : Local) : ¬p1151 s → ¬p257 s → p244 s → False := gm s 8 5 1 2
private theorem q814 (s : Local) : ¬p891 s → p155 s → False := g3 s 5 9 1
private theorem q815 (s : Local) : ¬p1251 s → ¬p285 s → False := g0 s 9 5 1
private theorem q816 (s : Local) : ¬p1251 s → ¬p286 s → p273 s → False := gm s 9 5 1 1
private theorem q817 (s : Local) : ¬p991 s → p185 s → False := g3 s 6 9 1
private theorem q818 (s : Local) : ¬p1261 s → ¬p289 s → p273 s → False := gm s 9 6 1 1
private theorem q819 (s : Local) : ¬p1271 s → ¬p291 s → False := g0 s 9 7 1
private theorem q820 (s : Local) : ¬p1271 s → ¬p292 s → p273 s → False := gm s 9 7 1 1
private theorem q821 (s : Local) : ¬p652 s → ¬p105 s → False := g0 s 3 5 2
private theorem q822 (s : Local) : ¬p545 s → ¬p72 s → False := g0 s 2 4 5
private theorem q823 (s : Local) : ¬p932 s → p188 s → False := g3 s 6 3 2
private theorem q824 (s : Local) : ¬p727 s → ¬p128 s → p142 s → False := gm s 4 2 7 2
private theorem q825 (s : Local) : ¬p1032 s → ¬p221 s → p217 s → False := gm s 7 3 2 2
private theorem q826 (s : Local) : ¬p1032 s → p218 s → False := g3 s 7 3 2
private theorem q827 (s : Local) : ¬p1132 s → ¬p251 s → p247 s → False := gm s 8 3 2 2
private theorem q828 (s : Local) : ¬p1132 s → p248 s → False := g3 s 8 3 2
private theorem q829 (s : Local) : ¬p1232 s → ¬p281 s → p277 s → False := gm s 9 3 2 2
private theorem q830 (s : Local) : ¬p1232 s → p278 s → False := g3 s 9 3 2
private theorem q831 (s : Local) : ¬p557 s → ¬p77 s → p82 s → False := gm s 2 5 7 2
private theorem q832 (s : Local) : ¬p558 s → ¬p77 s → p85 s → False := gm s 2 5 8 2
private theorem q833 (s : Local) : ¬p559 s → ¬p75 s → False := g0 s 2 5 9
private theorem q834 (s : Local) : ¬p559 s → ¬p76 s → p87 s → False := gm s 2 5 9 1
private theorem q835 (s : Local) : ¬p567 s → ¬p80 s → p82 s → False := gm s 2 6 7 2
private theorem q836 (s : Local) : ¬p568 s → p86 s → False := g3 s 2 6 8
private theorem q837 (s : Local) : ¬p929 s → ¬p188 s → p208 s → False := gm s 6 2 9 2
private theorem q838 (s : Local) : ¬p578 s → ¬p82 s → p84 s → False := gm s 2 7 8 1
private theorem q839 (s : Local) : ¬p578 s → p86 s → False := g3 s 2 7 8
private theorem q840 (s : Local) : ¬p1029 s → ¬p218 s → p238 s → False := gm s 7 2 9 2
private theorem q841 (s : Local) : ¬p1029 s → p239 s → False := g3 s 7 2 9
private theorem q842 (s : Local) : ¬p1129 s → ¬p246 s → False := g0 s 8 2 9
private theorem q843 (s : Local) : ¬p589 s → ¬p86 s → p88 s → False := gm s 2 8 9 2
private theorem q844 (s : Local) : ¬p1042 s → ¬p224 s → p217 s → False := gm s 7 4 2 2
private theorem q845 (s : Local) : ¬p1042 s → p218 s → False := g3 s 7 4 2
private theorem q846 (s : Local) : ¬p1142 s → ¬p254 s → p247 s → False := gm s 8 4 2 2
private theorem q847 (s : Local) : ¬p1142 s → p248 s → False := g3 s 8 4 2
private theorem q848 (s : Local) : ¬p1242 s → ¬p284 s → p277 s → False := gm s 9 4 2 2
private theorem q849 (s : Local) : ¬p1242 s → p278 s → False := g3 s 9 4 2
private theorem q850 (s : Local) : ¬p1152 s → ¬p255 s → False := g0 s 8 5 2
private theorem q851 (s : Local) : ¬p1152 s → ¬p256 s → p246 s → False := gm s 8 5 2 1
private theorem q852 (s : Local) : ¬p1152 s → ¬p257 s → p247 s → False := gm s 8 5 2 2
private theorem q853 (s : Local) : ¬p1252 s → ¬p285 s → False := g0 s 9 5 2
private theorem q854 (s : Local) : ¬p1252 s → ¬p286 s → p276 s → False := gm s 9 5 2 1
private theorem q855 (s : Local) : ¬p992 s → p188 s → False := g3 s 6 9 2
private theorem q856 (s : Local) : ¬p1262 s → ¬p288 s → False := g0 s 9 6 2
private theorem q857 (s : Local) : ¬p1262 s → p278 s → False := g3 s 9 6 2
private theorem q858 (s : Local) : ¬p943 s → ¬p194 s → p190 s → False := gm s 6 4 3 2
private theorem q859 (s : Local) : ¬p1043 s → ¬p223 s → p219 s → False := gm s 7 4 3 1
private theorem q860 (s : Local) : ¬p1043 s → ¬p224 s → p220 s → False := gm s 7 4 3 2
private theorem q861 (s : Local) : ¬p1043 s → p221 s → False := g3 s 7 4 3
private theorem q862 (s : Local) : ¬p658 s → ¬p107 s → p115 s → False := gm s 3 5 8 2
private theorem q863 (s : Local) : ¬p1143 s → ¬p253 s → p249 s → False := gm s 8 4 3 1
private theorem q864 (s : Local) : ¬p1143 s → ¬p254 s → p250 s → False := gm s 8 4 3 2
private theorem q865 (s : Local) : ¬p1143 s → p251 s → False := g3 s 8 4 3
private theorem q866 (s : Local) : ¬p1243 s → ¬p282 s → False := g0 s 9 4 3
private theorem q867 (s : Local) : ¬p1243 s → ¬p284 s → p280 s → False := gm s 9 4 3 2
private theorem q868 (s : Local) : ¬p1243 s → p281 s → False := g3 s 9 4 3
private theorem q869 (s : Local) : ¬p667 s → ¬p109 s → p111 s → False := gm s 3 6 7 1
private theorem q870 (s : Local) : ¬p939 s → ¬p190 s → p207 s → False := gm s 6 3 9 1
private theorem q871 (s : Local) : ¬p678 s → ¬p113 s → p115 s → False := gm s 3 7 8 2
private theorem q872 (s : Local) : ¬p1039 s → ¬p219 s → False := g0 s 7 3 9
private theorem q873 (s : Local) : ¬p1039 s → ¬p220 s → p237 s → False := gm s 7 3 9 1
private theorem q874 (s : Local) : ¬p1139 s → ¬p249 s → False := g0 s 8 3 9
private theorem q875 (s : Local) : ¬p1053 s → ¬p225 s → False := g0 s 7 5 3
private theorem q876 (s : Local) : ¬p1153 s → ¬p255 s → False := g0 s 8 5 3
private theorem q877 (s : Local) : ¬p1153 s → ¬p256 s → p249 s → False := gm s 8 5 3 1
private theorem q878 (s : Local) : ¬p1153 s → ¬p257 s → p250 s → False := gm s 8 5 3 2
private theorem q879 (s : Local) : ¬p1253 s → ¬p286 s → p279 s → False := gm s 9 5 3 1
private theorem q880 (s : Local) : ¬p1253 s → ¬p287 s → p280 s → False := gm s 9 5 3 2
private theorem q881 (s : Local) : ¬p993 s → ¬p209 s → p190 s → False := gm s 6 9 3 2
private theorem q882 (s : Local) : ¬p1263 s → ¬p290 s → p280 s → False := gm s 9 6 3 2
private theorem q883 (s : Local) : ¬p1263 s → p281 s → False := g3 s 9 6 3
private theorem q884 (s : Local) : ¬p1054 s → ¬p225 s → False := g0 s 7 5 4
private theorem q885 (s : Local) : ¬p884 s → ¬p174 s → False := g0 s 5 8 4
private theorem q886 (s : Local) : ¬p948 s → ¬p192 s → False := g0 s 6 4 8
private theorem q887 (s : Local) : ¬p948 s → ¬p193 s → p204 s → False := gm s 6 4 8 1
private theorem q888 (s : Local) : ¬p1154 s → ¬p255 s → False := g0 s 8 5 4
private theorem q889 (s : Local) : ¬p949 s → ¬p193 s → p207 s → False := gm s 6 4 9 1
private theorem q890 (s : Local) : ¬p1254 s → ¬p286 s → p282 s → False := gm s 9 5 4 1
private theorem q891 (s : Local) : ¬p1254 s → ¬p287 s → p283 s → False := gm s 9 5 4 2
private theorem q892 (s : Local) : ¬p778 s → ¬p142 s → p144 s → False := gm s 4 7 8 1
private theorem q893 (s : Local) : ¬p1264 s → ¬p290 s → p283 s → False := gm s 9 6 4 2
private theorem q894 (s : Local) : ¬p1264 s → p284 s → False := g3 s 9 6 4
private theorem q895 (s : Local) : ¬p985 s → ¬p204 s → False := g0 s 6 8 5
private theorem q896 (s : Local) : ¬p1058 s → ¬p225 s → False := g0 s 7 5 8
private theorem q897 (s : Local) : ¬p1165 s → ¬p258 s → False := g0 s 8 6 5
private theorem q898 (s : Local) : ¬p1165 s → ¬p259 s → p255 s → False := gm s 8 6 5 1
private theorem q899 (s : Local) : ¬p1165 s → ¬p260 s → p256 s → False := gm s 8 6 5 2
private theorem q900 (s : Local) : ¬p995 s → ¬p207 s → False := g0 s 6 9 5
private theorem q901 (s : Local) : ¬p1059 s → ¬p225 s → False := g0 s 7 5 9
private theorem q902 (s : Local) : ¬p1059 s → ¬p226 s → p237 s → False := gm s 7 5 9 1
private theorem q903 (s : Local) : ¬p1265 s → ¬p288 s → False := g0 s 9 6 5
private theorem q904 (s : Local) : ¬p1265 s → ¬p289 s → p285 s → False := gm s 9 6 5 1
private theorem q905 (s : Local) : ¬p1265 s → ¬p290 s → p286 s → False := gm s 9 6 5 2
private theorem q906 (s : Local) : ¬p1265 s → p287 s → False := g3 s 9 6 5
private theorem q907 (s : Local) : ¬p1159 s → ¬p255 s → False := g0 s 8 5 9
private theorem q908 (s : Local) : ¬p1095 s → ¬p237 s → False := g0 s 7 9 5
private theorem q909 (s : Local) : ¬p1275 s → ¬p291 s → False := g0 s 9 7 5
private theorem q910 (s : Local) : ¬p1275 s → ¬p293 s → p286 s → False := gm s 9 7 5 2
private theorem q911 (s : Local) : ¬p1096 s → ¬p237 s → False := g0 s 7 9 6
private theorem q912 (s : Local) : ¬p1169 s → ¬p258 s → False := g0 s 8 6 9
private theorem q913 (s : Local) : ¬p1276 s → ¬p291 s → False := g0 s 9 7 6
private theorem q914 (s : Local) : ¬p1276 s → ¬p292 s → p288 s → False := gm s 9 7 6 1
private theorem q915 (s : Local) : ¬p1208 s → ¬p270 s → False := g0 s 9 0 8
private theorem q916 (s : Local) : ¬p406 s → ¬p32 s → p49 s → False := gm s 1 0 6 2
private theorem q917 (s : Local) : ¬p319 s → ¬p3 s → False := g0 s 0 1 9
private theorem q918 (s : Local) : ¬p518 s → ¬p65 s → p85 s → False := gm s 2 1 8 2
private theorem q919 (s : Local) : ¬p420 s → ¬p36 s → False := g0 s 1 2 0
private theorem q920 (s : Local) : ¬p626 s → ¬p98 s → p109 s → False := gm s 3 2 6 2
private theorem q921 (s : Local) : ¬p627 s → ¬p98 s → p112 s → False := gm s 3 2 7 2
private theorem q922 (s : Local) : ¬p530 s → ¬p69 s → False := g0 s 2 3 0
private theorem q923 (s : Local) : ¬p531 s → ¬p69 s → False := g0 s 2 3 1
private theorem q924 (s : Local) : ¬p736 s → ¬p130 s → p138 s → False := gm s 4 3 6 1
private theorem q925 (s : Local) : ¬p737 s → ¬p131 s → p142 s → False := gm s 4 3 7 2
private theorem q926 (s : Local) : ¬p738 s → ¬p131 s → p145 s → False := gm s 4 3 8 2
private theorem q927 (s : Local) : ¬p641 s → ¬p103 s → p93 s → False := gm s 3 4 1 1
private theorem q928 (s : Local) : ¬p849 s → ¬p163 s → p177 s → False := gm s 5 4 9 1
private theorem q929 (s : Local) : ¬p957 s → ¬p195 s → False := g0 s 6 5 7
private theorem q930 (s : Local) : ¬p750 s → ¬p136 s → p120 s → False := gm s 4 5 0 1
private theorem q931 (s : Local) : ¬p750 s → ¬p137 s → p121 s → False := gm s 4 5 0 2
private theorem q932 (s : Local) : ¬p751 s → ¬p136 s → p123 s → False := gm s 4 5 1 1
private theorem q933 (s : Local) : ¬p751 s → ¬p137 s → p124 s → False := gm s 4 5 1 2
private theorem q934 (s : Local) : ¬p752 s → ¬p136 s → p126 s → False := gm s 4 5 2 1
private theorem q935 (s : Local) : ¬p958 s → ¬p195 s → False := g0 s 6 5 8
private theorem q936 (s : Local) : ¬p958 s → ¬p196 s → p204 s → False := gm s 6 5 8 1
private theorem q937 (s : Local) : ¬p959 s → ¬p195 s → False := g0 s 6 5 9
private theorem q938 (s : Local) : ¬p959 s → ¬p196 s → p207 s → False := gm s 6 5 9 1
private theorem q939 (s : Local) : ¬p1069 s → ¬p228 s → False := g0 s 7 6 9
private theorem q940 (s : Local) : ¬p1179 s → ¬p261 s → False := g0 s 8 7 9
private theorem q941 (s : Local) : ¬p971 s → ¬p203 s → p184 s → False := gm s 6 7 1 2
private theorem q942 (s : Local) : ¬p971 s → p185 s → False := g3 s 6 7 1
private theorem q943 (s : Local) : ¬p1280 s → ¬p294 s → False := g0 s 9 8 0
private theorem q944 (s : Local) : ¬p323 s → ¬p332 s → False := gtot s 0 2 3
private theorem q945 (s : Local) : ¬p335 s → ¬p353 s → False := gtot s 0 3 5
private theorem q946 (s : Local) : ¬p345 s → ¬p354 s → False := gtot s 0 4 5
private theorem q947 (s : Local) : ¬p357 s → ¬p375 s → False := gtot s 0 5 7
private theorem q948 (s : Local) : p365 s → p20 s → ¬p17 s → False := gle s 0 6 5 3
private theorem q949 (s : Local) : ¬p368 s → ¬p386 s → False := gtot s 0 6 8
private theorem q950 (s : Local) : ¬p429 s → ¬p492 s → False := gtot s 1 2 9
private theorem q951 (s : Local) : ¬p434 s → ¬p443 s → False := gtot s 1 3 4
private theorem q952 (s : Local) : ¬p435 s → ¬p453 s → False := gtot s 1 3 5
private theorem q953 (s : Local) : ¬p437 s → ¬p473 s → False := gtot s 1 3 7
private theorem q954 (s : Local) : ¬p439 s → ¬p493 s → False := gtot s 1 3 9
private theorem q955 (s : Local) : ¬p445 s → ¬p454 s → False := gtot s 1 4 5
private theorem q956 (s : Local) : ¬p448 s → ¬p484 s → False := gtot s 1 4 8
private theorem q957 (s : Local) : ¬p449 s → ¬p494 s → False := gtot s 1 4 9
private theorem q958 (s : Local) : ¬p457 s → ¬p475 s → False := gtot s 1 5 7
private theorem q959 (s : Local) : ¬p458 s → ¬p485 s → False := gtot s 1 5 8
private theorem q960 (s : Local) : ¬p468 s → ¬p486 s → False := gtot s 1 6 8
private theorem q961 (s : Local) : ¬p479 s → ¬p497 s → False := gtot s 1 7 9
private theorem q962 (s : Local) : ¬p482 s → ¬p55 s → p36 s → False := gm s 1 8 2 1
private theorem q963 (s : Local) : ¬p497 s → p53 s → False := g3 s 1 9 7
private theorem q964 (s : Local) : ¬p503 s → ¬p530 s → False := gtot s 2 0 3
private theorem q965 (s : Local) : ¬p517 s → ¬p65 s → p82 s → False := gm s 2 1 7 2
private theorem q966 (s : Local) : ¬p518 s → ¬p581 s → False := gtot s 2 1 8
private theorem q967 (s : Local) : ¬p545 s → ¬p554 s → False := gtot s 2 4 5
private theorem q968 (s : Local) : ¬p556 s → ¬p565 s → False := gtot s 2 5 6
private theorem q969 (s : Local) : ¬p558 s → ¬p585 s → False := gtot s 2 5 8
private theorem q970 (s : Local) : ¬p559 s → ¬p595 s → False := gtot s 2 5 9
private theorem q971 (s : Local) : ¬p568 s → ¬p586 s → False := gtot s 2 6 8
private theorem q972 (s : Local) : ¬p585 s → ¬p84 s → False := g0 s 2 8 5
private theorem q973 (s : Local) : ¬p591 s → p65 s → False := g3 s 2 9 1
private theorem q974 (s : Local) : ¬p598 s → ¬p87 s → False := g0 s 2 9 8
private theorem q975 (s : Local) : ¬p614 s → ¬p641 s → False := gtot s 3 1 4
private theorem q976 (s : Local) : ¬p667 s → p113 s → False := g3 s 3 6 7
private theorem q977 (s : Local) : ¬p705 s → ¬p750 s → False := gtot s 4 0 5
private theorem q978 (s : Local) : ¬p715 s → ¬p751 s → False := gtot s 4 1 5
private theorem q979 (s : Local) : ¬p718 s → ¬p123 s → False := g0 s 4 1 8
private theorem q980 (s : Local) : ¬p725 s → ¬p752 s → False := gtot s 4 2 5
private theorem q981 (s : Local) : ¬p737 s → ¬p130 s → p141 s → False := gm s 4 3 7 1
private theorem q982 (s : Local) : ¬p779 s → ¬p143 s → p148 s → False := gm s 4 7 9 2
private theorem q983 (s : Local) : ¬p908 s → ¬p980 s → False := gtot s 6 0 8
private theorem q984 (s : Local) : ¬p909 s → p209 s → False := g3 s 6 0 9
private theorem q985 (s : Local) : ¬p923 s → ¬p932 s → False := gtot s 6 2 3
private theorem q986 (s : Local) : ¬p934 s → ¬p943 s → False := gtot s 6 3 4
private theorem q987 (s : Local) : ¬p939 s → ¬p993 s → False := gtot s 6 3 9
private theorem q988 (s : Local) : ¬p958 s → ¬p985 s → False := gtot s 6 5 8
private theorem q989 (s : Local) : ¬p959 s → ¬p995 s → False := gtot s 6 5 9
private theorem q990 (s : Local) : ¬p981 s → ¬p205 s → p183 s → False := gm s 6 8 1 1
private theorem q991 (s : Local) : ¬p998 s → ¬p209 s → p205 s → False := gm s 6 9 8 2
private theorem q992 (s : Local) : ¬p1013 s → ¬p1031 s → False := gtot s 7 1 3
private theorem q993 (s : Local) : ¬p1019 s → ¬p1091 s → False := gtot s 7 1 9
private theorem q994 (s : Local) : ¬p1023 s → ¬p1032 s → False := gtot s 7 2 3
private theorem q995 (s : Local) : p1023 s → p218 s → ¬p221 s → False := gle s 7 2 3 3
private theorem q996 (s : Local) : ¬p1034 s → ¬p1043 s → False := gtot s 7 3 4
private theorem q997 (s : Local) : ¬p1039 s → ¬p1093 s → False := gtot s 7 3 9
private theorem q998 (s : Local) : ¬p1045 s → ¬p1054 s → False := gtot s 7 4 5
private theorem q999 (s : Local) : ¬p1059 s → ¬p1095 s → False := gtot s 7 5 9
private theorem q1000 (s : Local) : ¬p1092 s → p218 s → False := g3 s 7 9 2
private theorem q1001 (s : Local) : ¬p1107 s → ¬p1170 s → False := gtot s 8 0 7
private theorem q1002 (s : Local) : ¬p1114 s → ¬p1141 s → False := gtot s 8 1 4
private theorem q1003 (s : Local) : ¬p1115 s → ¬p1151 s → False := gtot s 8 1 5
private theorem q1004 (s : Local) : ¬p1124 s → ¬p247 s → p252 s → False := gm s 8 2 4 1
private theorem q1005 (s : Local) : ¬p1145 s → ¬p1154 s → False := gtot s 8 4 5
private theorem q1006 (s : Local) : ¬p1156 s → ¬p1165 s → False := gtot s 8 5 6
private theorem q1007 (s : Local) : p1156 s → p255 s → ¬p258 s → False := gle s 8 5 6 1
private theorem q1008 (s : Local) : ¬p1212 s → ¬p1221 s → False := gtot s 9 1 2
private theorem q1009 (s : Local) : ¬p1213 s → ¬p1231 s → False := gtot s 9 1 3
private theorem q1010 (s : Local) : ¬p1225 s → ¬p1252 s → False := gtot s 9 2 5
private theorem q1011 (s : Local) : p1225 s → p278 s → ¬p287 s → False := gle s 9 2 5 3
private theorem q1012 (s : Local) : ¬p1226 s → ¬p1262 s → False := gtot s 9 2 6
private theorem q1013 (s : Local) : ¬p1237 s → ¬p1273 s → False := gtot s 9 3 7
private theorem q1014 (s : Local) : p1242 s → p282 s → ¬p276 s → False := gle s 9 4 2 1
private theorem q1015 (s : Local) : ¬p1245 s → ¬p1254 s → False := gtot s 9 4 5
private theorem q1016 (s : Local) : ¬p1256 s → ¬p1265 s → False := gtot s 9 5 6
private theorem q1017 (s : Local) : p1256 s → p286 s → ¬p289 s → False := gle s 9 5 6 2
private theorem q1018 (s : Local) : ¬p1257 s → ¬p1275 s → False := gtot s 9 5 7
private theorem q1019 (s : Local) : ¬p1267 s → ¬p1276 s → False := gtot s 9 6 7
private theorem q1020 (s : Local) : p349 s → p594 s → False := s.c 0 2 4 9 (by decide) (by decide) (by decide)
private theorem q1021 (s : Local) : p358 s → p585 s → False := s.c 0 2 5 8 (by decide) (by decide) (by decide)
private theorem q1022 (s : Local) : p690 s → p909 s → False := s.b 0 3 6 9 (by decide) (by decide) (by decide)
private theorem q1023 (s : Local) : p459 s → p795 s → False := s.c 1 4 5 9 (by decide) (by decide) (by decide)
private theorem q1024 (s : Local) : p791 s → p1119 s → False := s.b 1 4 8 9 (by decide) (by decide) (by decide)
private theorem q1025 (s : Local) : p779 s → p997 s → False := s.c 4 6 7 9 (by decide) (by decide) (by decide)
private theorem q1026 (s : Local) : p849 s → p1245 s → p1240 s → p349 s → p341 s → p440 s → False := s.e 4 5 9 0 1 (by decide) (by decide) (by decide) (by decide)
private theorem q1027 (s : Local) : p1240 s → p349 s → p341 s → p440 s → p442 s → p541 s → False := s.e 4 9 0 1 2 (by decide) (by decide) (by decide) (by decide)
private theorem q1028 (s : Local) : p1058 s → p1157 s → p1151 s → p458 s → p454 s → p751 s → False := s.e 5 7 8 1 4 (by decide) (by decide) (by decide) (by decide)
private theorem q1029 (s : Local) : p225 s → ¬p923 s → p243 s → ¬p254 s → p192 s → ¬p221 s → ¬p224 s → ¬p1045 s → ¬p1035 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
  let h0 := C (fun (x : ¬p220 s) => q636 s a8 x a0)
  let h1 := C (fun (x : ¬p190 s) => q610 s (q267 s (C (fun (x : ¬p1043 s) => q860 s x a6 h0))) x a4)
  let h2 := fun (x : p1021 s) => q160 s x (C (fun (x : ¬p912 s) => q358 s x (C (fun (x : ¬p188 s) => q526 s a1 x h1))))
  let h3 := fun (x : p1143 s) => q271 s x (C (fun (x : ¬p1034 s) => q614 s x a5 (C (fun (x : ¬p223 s) => q676 s a7 x a0))))
  let h4 := q181 s (C (fun (x : ¬p1131 s) => q800 s x (q864 s h3 a3) a2))
  q766 s h2 (C (fun (x : ¬p215 s) => q405 s h4 x h0))
private theorem q1030 (s : Local) : ¬p285 s → p123 s → p454 s → p1151 s → p958 s → p1156 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := C (fun (x : ¬p1258 s) => q728 s x a0)
  let h1 := q332 s a4 a5 a3 (C (fun (x : ¬p458 s) => q959 s x (fun (x : p485 s) => q203 s x h0))) a2
  let h2 := C (fun (x : ¬p136 s) => q932 s h1 x a1)
  let h3 := C (q797 s (fun (x : p651 s) => q169 s x (C (fun (x : ¬p715 s) => q978 s x h1))))
  let h4 := C (fun (x : ¬p143 s) => q679 s (fun (x : p775 s) => q295 s x (C (fun (x : ¬p1257 s) => q723 s x a0))) x h2)
  let h5 := C (fun (x : ¬p776 s) => q694 s x (C (fun (x : ¬p140 s) => q673 s (fun (x : p765 s) => q289 s x a5) x h2)))
  q871 s (fun (x : p678 s) => q270 s x (C (fun (x : ¬p787 s) => q704 s x h4))) (q976 s (fun (x : p667 s) => q266 s x h5)) (C (fun (x : ¬p115 s) => q643 s (fun (x : p685 s) => q281 s x h0) x h3))
private theorem q1031 (s : Local) : ¬p51 s → p189 s → p676 s → p373 s → p1170 s → p378 s → False := q1030 (rotate s 2)
private theorem q1032 (s : Local) : ¬p246 s → p108 s → p923 s → p1226 s → p429 s → p1221 s → False := q1030 (mirror (rotate s 8))
private theorem q1033 (s : Local) : ¬p279 s → p141 s → p1034 s → p337 s → p530 s → p332 s → False := q1030 (mirror (rotate s 9))
private theorem q1034 (s : Local) : ¬p12 s → p174 s → p1145 s → p448 s → p641 s → p443 s → False := q1030 (mirror (rotate s 0))
private theorem q1035 (s : Local) : p220 s → p192 s → ¬p923 s → p274 s → ¬p1023 s → ¬p1013 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := q160 s (C (fun (x : ¬p1021 s) => q766 s x (C (fun (x : ¬p215 s) => q405 s a5 x a0))))
  let h1 := C (fun (x : ¬p934 s) => q610 s x (q526 s a2 (q358 s h0)) a1)
  let h2 := fun (x : p1221 s) => q166 s x (C (fun (x : ¬p1012 s) => q363 s x (C (fun (x : ¬p218 s) => q529 s a4 x a0))))
  let h3 := q244 s (C (fun (x : ¬p1242 s) => q849 s x (C (fun (x : ¬p278 s) => q774 s h2 x a3))))
  q860 s (fun (x : p1043 s) => q267 s x h1) (q557 s h3) a0
private theorem q1036 (s : Local) : ¬p934 s → ¬p220 s → p219 s → ¬p1113 s → ¬p823 s → ¬p913 s → ¬p923 s → p192 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  let h0 := C (fun (x : ¬p190 s) => q610 s a0 x a7)
  let h1 := C (fun (x : ¬p185 s) => q400 s a5 x h0)
  let h2 := C (q604 s (q262 s (C (q986 s a0))))
  let h3 := C (fun (x : ¬p912 s) => q358 s x (C (fun (x : ¬p188 s) => q526 s a6 x h0)))
  let h4 := q411 s a3 (q769 s (fun (x : p1121 s) => q162 s x h3))
  let h5 := C (fun (x : ¬p155 s) => q355 s (q155 s (C (fun (x : ¬p921 s) => q763 s x h1))) x (C (fun (x : ¬p157 s) => q521 s a4 x h2)))
  let h6 := q366 s (fun (x : p1010 s) => q46 s x (C (fun (x : ¬p901 s) => q482 s x h1))) (q766 s (fun (x : p1021 s) => q160 s x h3))
  let h7 := q791 s (q198 s (C (fun (x : ¬p891 s) => q814 s x h5)))
  let h8 := q873 s (q284 s (C (fun (x : ¬p993 s) => q881 s x h7 h0))) a1
  let h9 := q619 s (fun (x : p1130 s) => q106 s x (C (fun (x : ¬p1003 s) => q661 s x h6 a2))) h4
  q507 s (q132 s (C (fun (x : ¬p1090 s) => q753 s x h8))) h9
private theorem q1037 (s : Local) : ¬p934 s → ¬p220 s → ¬p913 s → ¬p823 s → ¬p1113 s → ¬p923 s → p192 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (fun (x : ¬p190 s) => q610 s a0 x a6)
  let h1 := fun (x : p993 s) => q284 s x (C (fun (x : ¬p1039 s) => q872 s x (fun (x : p219 s) => q1036 s a0 a1 x a4 a3 a2 a5 a6)))
  let h2 := C (q604 s (q262 s (C (q986 s a0))))
  let h3 := q155 s (C (fun (x : ¬p921 s) => q763 s x (C (fun (x : ¬p185 s) => q400 s a2 x h0))))
  let h4 := fun (x : p891 s) => q198 s x (C (fun (x : ¬p919 s) => q791 s x (C (fun (x : ¬p209 s) => q881 s h1 x h0))))
  q355 s h3 (q814 s h4) (C (fun (x : ¬p157 s) => q521 s a3 x h2))
private theorem q1038 (s : Local) : ¬p958 s → ¬p224 s → ¬p1025 s → ¬p188 s → ¬p945 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (fun (x : ¬p924 s) => q552 s x a3 (C (fun (x : ¬p193 s) => q670 s a4 x (C (q935 s a0)))))
  let h1 := C (q896 s (q302 s (C (q988 s a0))))
  q844 s (fun (x : p1042 s) => q238 s x h0) a1 (C (fun (x : ¬p217 s) => q570 s a2 x h1))
private theorem q1039 (s : Local) : p1258 s → p16 s → ¬p468 s → False := fun a0 a1 a2 =>
  q488 s (fun (x : p368 s) => q47 s x (C (q960 s a2))) (C (fun (x : ¬p26 s) => q727 s (fun (x : p385 s) => q121 s x a0) x a1))
private theorem q1040 (s : Local) : p581 s → p115 s → ¬p791 s → False := q1039 (rotate s 3)
private theorem q1041 (s : Local) : p341 s → p283 s → ¬p1131 s → False := q1039 (mirror (rotate s 0))
private theorem q1042 (s : Local) : p274 s → p192 s → ¬p923 s → ¬p1023 s → ¬p823 s → ¬p934 s → ¬p281 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (fun (x : ¬p1231 s) => q804 s x a6 a0)
  q1035 s (C (fun (x : ¬p220 s) => q1037 s a5 x (q180 s h0) a4 (q183 s h0) a2 a1)) a1 a2 a0 a3 (q182 s h0)
private theorem q1043 (s : Local) : ¬p1213 s → p219 s → p249 s → p192 s → p277 s → p280 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := C (fun (x : ¬p275 s) => q420 s a0 x a5)
  let h1 := C (fun (x : ¬p1232 s) => q829 s x (q421 s a0) a4)
  let h2 := C (fun (x : ¬p1221 s) => q775 s x h0)
  let h3 := q443 s (q192 s (C (fun (x : ¬p1241 s) => q809 s x h0)))
  let h4 := q526 s (q227 s h1) (q358 s (q163 s h2))
  let h5 := C (fun (x : ¬p1142 s) => q846 s x h3 (C (fun (x : ¬p247 s) => q533 s (q231 s h1) x a2)))
  let h6 := C (fun (x : ¬p223 s) => q859 s (fun (x : p1043 s) => q267 s x (C (fun (x : ¬p934 s) => q610 s x h4 a3))) x a1)
  q556 s (q243 s h5) (q363 s (q166 s h2)) h6
private theorem q1044 (s : Local) : ¬p1275 s → p45 s → p15 s → p72 s → p289 s → p286 s → False := q1043 (mirror (rotate s 9))
private theorem q1045 (s : Local) : p136 s → p88 s → ¬p765 s → ¬p785 s → False := fun a0 a1 a2 a3 =>
  let h0 := fun (x : p568 s) => q239 s x (C (fun (x : ¬p786 s) => q699 s x (C (fun (x : ¬p140 s) => q673 s a2 x a0))))
  let h1 := fun (x : p589 s) => q245 s x (C (fun (x : ¬p798 s) => q705 s x (C (fun (x : ¬p146 s) => q685 s a3 x a0))))
  q836 s h0 (C (fun (x : ¬p86 s) => q843 s h1 x a1))
private theorem q1046 (s : Local) : ¬p254 s → p752 s → p352 s → p72 s → p60 s → ¬p16 s → ¬p565 s → ¬p1045 s → ¬p1156 s → p247 s → ¬p1145 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
  let h0 := q557 s (q243 s (C (fun (x : ¬p1142 s) => q846 s x a0 a9)))
  let h1 := q712 s a8 (q682 s a10 a0)
  let h2 := C (q739 s (q124 s (C (fun (x : ¬p1160 s) => q738 s x h1))))
  let h3 := C (fun (x : ¬p1167 s) => q734 s x h1)
  let h4 := C (fun (x : ¬p357 s) => q461 s x a5 (C (q730 s (fun (x : p376 s) => q122 s x h3))))
  let h5 := q568 s a6 (q582 s (fun (x : p576 s) => q254 s x h3))
  q339 s (C (fun (x : ¬p1050 s) => q710 s x (q677 s a7 h0) h2)) h4 a2 (C (fun (x : ¬p550 s) => q522 s x h5 a4)) (C (fun (x : ¬p554 s) => q549 s x h5 a3)) a1
private theorem q1047 (s : Local) : p225 s → p244 s → p241 s → p189 s → ¬p221 s → ¬p1035 s → ¬p1045 s → ¬p1025 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  let h0 := fun (x : p1143 s) => q271 s x (C (fun (x : ¬p1034 s) => q614 s x a4 (C (fun (x : ¬p223 s) => q676 s a6 x a0))))
  let h1 := q865 s h0
  let h2 := C (fun (x : ¬p220 s) => q636 s a5 x a0)
  let h3 := C (fun (x : ¬p215 s) => q405 s (q181 s (C (fun (x : ¬p1131 s) => q801 s x h1 a1))) x h2)
  let h4 := C (fun (x : ¬p212 s) => q662 s (q106 s (C (fun (x : ¬p1130 s) => q620 s x h1 a2))) x h2)
  let h5 := q482 s (q46 s (C (fun (x : ¬p1010 s) => q367 s x h4)))
  let h6 := q225 s (C (fun (x : ¬p1032 s) => q825 s x a4 (C (fun (x : ¬p217 s) => q570 s a7 x a0))))
  q357 s (q160 s (C (fun (x : ¬p1021 s) => q766 s x h3))) h5 (C (fun (x : ¬p187 s) => q525 s h6 x a3))
private theorem q1048 (s : Local) : p1058 s → p1157 s → ¬p468 s → p1250 s → p1258 s → p1159 s → p1251 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (q785 s (q337 s a0 a1 a5 a4 a6))
  let h1 := C (fun (x : ¬p50 s) => q789 s a2 x (C (fun (x : ¬p55 s) => q470 s (fun (x : p485 s) => q203 s x a4) x h0)))
  let h2 := C (fun (x : ¬p487 s) => q498 s x (q790 s a2) (C (fun (x : ¬p52 s) => q462 s (fun (x : p475 s) => q199 s x a1) x h0)))
  let h3 := C (fun (x : ¬p25 s) => q726 s (fun (x : p385 s) => q121 s x a4) x (C (q474 s (q336 s a0 a1 a5 a4 a3))))
  q477 s (fun (x : p367 s) => q45 s x (C (fun (x : ¬p476 s) => q480 s x h1))) (C (fun (x : ¬p23 s) => q496 s (fun (x : p378 s) => q50 s x h2) x h3))
private theorem q1049 (s : Local) : ¬p221 s → ¬p1156 s → ¬p468 s → ¬p254 s → ¬p284 s → ¬p16 s → p243 s → ¬p224 s → ¬p1045 s → ¬p923 s → p225 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
  let h0 := C (q669 s (q288 s (C (q998 s a8))))
  let h1 := fun (x : p343 s) => q92 s x (C (fun (x : ¬p1034 s) => q614 s x a0 (C (fun (x : ¬p223 s) => q676 s a8 x a10))))
  let h2 := C (q1029 s a10 a9 a6 a3 h0 a0 a7 a8)
  let h3 := C (fun (x : ¬p354 s) => q668 s x a5 (C (q601 s h1)))
  let h4 := q712 s a1 (q682 s (q113 s h3) a3)
  let h5 := q480 s (fun (x : p476 s) => q205 s x (C (fun (x : ¬p1167 s) => q734 s x h4)))
  let h6 := q879 s (fun (x : p1253 s) => q280 s x h2) (q688 s (q115 s h3) a4)
  let h7 := C (q664 s (fun (x : p383 s) => q108 s x (C (fun (x : ¬p1238 s) => q665 s x h6))))
  q470 s (q43 s (C (fun (x : ¬p358 s) => q468 s x a5 h7))) (q789 s a2 h5) (C (q397 s (fun (x : p453 s) => q175 s x h2)))
private theorem q1050 (s : Local) : ¬p1156 s → ¬p1045 s → ¬p1225 s → ¬p468 s → ¬p254 s → ¬p284 s → ¬p16 s → p243 s → ¬p1024 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
  let h0 := C (q707 s (q303 s (C (q1006 s a0))))
  let h1 := C (fun (x : ¬p218 s) => q556 s a8 x (C (fun (x : ¬p223 s) => q676 s a1 x h0)))
  let h2 := C (fun (x : ¬p221 s) => q1049 s x a0 a3 a4 a5 a6 a7 (q557 s a8) a1 (q225 s (C (fun (x : ¬p1032 s) => q826 s x h1))) h0)
  let h3 := C (fun (x : ¬p1023 s) => q530 s x h2)
  let h4 := q828 s (fun (x : p1132 s) => q229 s x h3)
  let h5 := q577 s a2 (q830 s (fun (x : p1232 s) => q230 s x h3))
  let h6 := q768 s (fun (x : p1121 s) => q165 s x (C (fun (x : ¬p1012 s) => q363 s x h1))) h4
  let h7 := q538 s (fun (x : p1120 s) => q84 s x (C (fun (x : ¬p1002 s) => q594 s x h1))) h4
  let h8 := C (q384 s (fun (x : p1210 s) => q58 s x (C (fun (x : ¬p1101 s) => q513 s x h7 a7))))
  let h9 := fun (x : p1251 s) => q204 s x (C (fun (x : ¬p1115 s) => q466 s x h6 (C (q711 s a0))))
  q816 s h9 h5 h8
private theorem q1051 (s : Local) : ¬p12 s → ¬p1023 s → p253 s → p222 s → False := fun a0 a1 a2 a3 =>
  let h0 := C (fun (x : ¬p245 s) => q442 s (q34 s (C (fun (x : ¬p341 s) => q425 s x a0))) x a2)
  let h1 := C (fun (x : ¬p220 s) => q613 s (q92 s (C (fun (x : ¬p343 s) => q601 s x a0))) x a3)
  q363 s (q165 s (C (fun (x : ¬p1121 s) => q769 s x h0))) (C (fun (x : ¬p218 s) => q529 s a1 x h1))
private theorem q1052 (s : Local) : ¬p12 s → p253 s → p222 s → False := fun a0 a1 a2 =>
  let h0 := C (fun (x : ¬p248 s) => q558 s (q71 s (C (fun (x : ¬p342 s) => q545 s x a0))) x a1)
  q828 s (fun (x : p1132 s) => q229 s x (C (fun (x : ¬p1023 s) => q1051 s a0 x a1 a2))) h0
private theorem q1053 (s : Local) : ¬p279 s → p220 s → p189 s → False := q1052 (rotate s 9)
private theorem q1054 (s : Local) : ¬p6 s → p192 s → ¬p16 s → ¬p287 s → p225 s → ¬p1023 s → ¬p468 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (q994 s a5)
  let h1 := C (fun (x : ¬p321 s) => q342 s x a0)
  let h2 := C (q960 s a6)
  let h3 := C (q347 s (q7 s (C (fun (x : ¬p323 s) => q346 s x a0))))
  let h4 := C (fun (x : ¬p356 s) => q453 s x a2 (C (q486 s (fun (x : p368 s) => q47 s x h2))))
  let h5 := q529 s a5 (q363 s (q11 s h1))
  let h6 := C (fun (x : ¬p1035 s) => q636 s x h5 a4)
  let h7 := q526 s (q225 s h0) (q358 s (q9 s h1))
  let h8 := q518 s (q217 s h0) (q352 s (q8 s h1))
  let h9 := q627 s (fun (x : p353 s) => q98 s x h6) a2
  let h10 := q28 s (C (fun (x : ¬p339 s) => q422 s x h9))
  let h11 := C (q1009 s (q27 s (C (fun (x : ¬p331 s) => q385 s x h9))))
  let h12 := C (fun (x : ¬p1236 s) => q656 s x (q880 s (fun (x : p1253 s) => q280 s x h6) a3) (C (q747 s (q208 s h2))))
  let h13 := C (fun (x : ¬p736 s) => q924 s x h8 (C (q672 s (q110 s h4))))
  let h14 := q209 s (C (fun (x : ¬p489 s) => q796 s x (q790 s a6) (C (fun (x : ¬p58 s) => q424 s h10 x h3))))
  q320 s h13 (C (fun (x : ¬p934 s) => q610 s x h7 a1)) (C (fun (x : ¬p939 s) => q870 s x h7 (C (q748 s h14)))) h12 h11 (C (fun (x : ¬p439 s) => q954 s x h10))
private theorem q1055 (s : Local) : ¬p9 s → ¬p1225 s → p223 s → ¬p1145 s → ¬p1125 s → ¬p1156 s → p76 s → ¬p16 s → ¬p468 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
  let h0 := C (q486 s (fun (x : p368 s) => q47 s x (C (q960 s a8))))
  let h1 := C (q418 s (q27 s (C (fun (x : ¬p331 s) => q385 s x a0))))
  let h2 := C (fun (x : ¬p80 s) => q568 s (q74 s (C (fun (x : ¬p356 s) => q453 s x a7 h0))) x a6)
  let h3 := C (q734 s (q254 s (C (fun (x : ¬p576 s) => q582 s x h2))))
  let h4 := C (fun (x : ¬p256 s) => q712 s a5 x h3)
  let h5 := q243 s (C (fun (x : ¬p1142 s) => q847 s x (C (fun (x : ¬p248 s) => q573 s a4 x h4))))
  let h6 := fun (x : p1242 s) => q246 s x (C (fun (x : ¬p1124 s) => q559 s x (C (fun (x : ¬p254 s) => q682 s a3 x h4))))
  let h7 := fun (x : p1121 s) => q165 s x (C (fun (x : ¬p1012 s) => q363 s x (C (fun (x : ¬p218 s) => q556 s h5 x a2))))
  let h8 := C (fun (x : ¬p1251 s) => q816 s x (q577 s a1 (q849 s h6)) h1)
  q467 s (q204 s h8) (q769 s h7) h4
private theorem q1056 (s : Local) : ¬p554 s → ¬p1023 s → ¬p468 s → ¬p1156 s → p223 s → ¬p1145 s → p192 s → ¬p287 s → ¬p16 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
  let h0 := C (fun (x : ¬p1034 s) => q614 s x (q530 s a1) a4)
  let h1 := C (q486 s (fun (x : p368 s) => q47 s x (C (q960 s a2))))
  let h2 := C (q707 s (q303 s (C (q1006 s a3))))
  let h3 := C (fun (x : ¬p352 s) => q564 s x a8 (C (fun (x : ¬p6 s) => q1054 s x a6 a8 a7 h2 a1 a2)))
  let h4 := C (fun (x : ¬p76 s) => q549 s a0 x (C (q520 s (fun (x : p543 s) => q216 s x h0))))
  let h5 := C (fun (x : ¬p80 s) => q568 s (q74 s (C (fun (x : ¬p356 s) => q453 s x a8 h1))) x h4)
  let h6 := C (q734 s (q254 s (C (fun (x : ¬p576 s) => q582 s x h5))))
  let h7 := C (fun (x : ¬p353 s) => q627 s x a8 (C (fun (x : ¬p9 s) => q1055 s x (q78 s h3) a4 a5 (q77 s h3) a3 h4 a8 a2)))
  q642 s (q100 s h7) (q865 s (fun (x : p1143 s) => q271 s x h0)) (C (fun (x : ¬p256 s) => q712 s a3 x h6))
private theorem q1057 (s : Local) : p353 s → p554 s → ¬p468 s → ¬p16 s → ¬p1156 s → ¬p1023 s → ¬p251 s → ¬p281 s → p225 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
  let h0 := q101 s a0
  let h1 := q637 s (q98 s a0) (q530 s a5)
  let h2 := q712 s a4 (q642 s (q100 s a0) a6)
  let h3 := C (q517 s (q217 s (C (q994 s a5))))
  let h4 := C (fun (x : ¬p6 s) => q1054 s x (C (q669 s (q232 s a1))) a3 (q646 s h0) a8 a5 a2)
  let h5 := C (q486 s (fun (x : p368 s) => q47 s x (C (q960 s a2))))
  let h6 := C (fun (x : ¬p1167 s) => q734 s x h2)
  let h7 := C (fun (x : ¬p352 s) => q564 s x a3 h4)
  let h8 := C (fun (x : ¬p356 s) => q453 s x a3 h5)
  let h9 := C (q739 s (q124 s (C (fun (x : ¬p1160 s) => q738 s x h2))))
  let h10 := C (q911 s (fun (x : p1096 s) => q310 s x (C (fun (x : ¬p1169 s) => q912 s x h2))))
  let h11 := q457 s (q39 s h8) (q480 s (fun (x : p476 s) => q205 s x h6))
  let h12 := C (fun (x : ¬p357 s) => q461 s x a3 (C (q730 s (fun (x : p376 s) => q122 s x h6))))
  let h13 := q568 s (q74 s h8) (q582 s (fun (x : p576 s) => q254 s x h6))
  let h14 := C (fun (x : ¬p1257 s) => q724 s x (q645 s h0 a7) (C (q913 s (fun (x : p1276 s) => q311 s x h6))))
  let h15 := q673 s (q110 s h8) (q694 s (fun (x : p776 s) => q298 s x h6))
  let h16 := C (fun (x : ¬p752 s) => q934 s x h15 h3)
  let h17 := fun (x : p559 s) => q338 s (C (fun (x : ¬p1059 s) => q902 s x h1 h10)) h14 (C (q1010 s (q78 s h7))) x a1 h16
  let h18 := q522 s (fun (x : p550 s) => q339 s (C (fun (x : ¬p1050 s) => q710 s x h1 h9)) h12 h7 x a1 h16) h13
  let h19 := q786 s (fun (x : p459 s) => q159 s x (C (q970 s h17))) h11
  q379 s (fun (x : p490 s) => q15 s x (C (fun (x : ¬p509 s) => q381 s x h18))) h19
private theorem q1058 (s : Local) : p256 s → p273 s → ¬p1225 s → p223 s → ¬p1145 s → ¬p1125 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := fun (x : p1242 s) => q246 s x (C (fun (x : ¬p1124 s) => q559 s x (C (fun (x : ¬p254 s) => q682 s a4 x a0))))
  let h1 := C (fun (x : ¬p1251 s) => q816 s x (q577 s a2 (q849 s h0)) a1)
  let h2 := q243 s (C (fun (x : ¬p1142 s) => q847 s x (C (fun (x : ¬p248 s) => q573 s a5 x a0))))
  let h3 := fun (x : p1121 s) => q165 s x (C (fun (x : ¬p1012 s) => q363 s x (C (fun (x : ¬p218 s) => q556 s h2 x a3))))
  q467 s (q204 s h1) (q769 s h3) a0
private theorem q1059 (s : Local) : ¬p1023 s → p223 s → ¬p1156 s → ¬p468 s → ¬p1145 s → ¬p16 s → p192 s → ¬p287 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  let h0 := C (fun (x : ¬p1034 s) => q614 s x (q530 s a0) a1)
  let h1 := C (q707 s (q303 s (C (q1006 s a2))))
  let h2 := q519 s (q217 s (C (q994 s a0)))
  let h3 := C (q486 s (fun (x : p368 s) => q47 s x (C (q960 s a3))))
  let h4 := C (fun (x : ¬p352 s) => q564 s x a5 (C (fun (x : ¬p6 s) => q1054 s x a6 a5 a7 h1 a0 a3)))
  let h5 := C (q672 s (q110 s (C (fun (x : ¬p356 s) => q453 s x a5 h3))))
  let h6 := q77 s h4
  let h7 := q78 s h4
  let h8 := fun (x : p353 s) => q1057 s x (C (fun (x : ¬p554 s) => q1056 s x a0 a3 a2 a1 a4 a6 a7 a5)) a3 a5 a2 a0 (q865 s (fun (x : p1143 s) => q271 s x h0)) (q868 s (fun (x : p1243 s) => q272 s x h0)) h1
  let h9 := q627 s h8 a5
  let h10 := C (fun (x : ¬p331 s) => q385 s x h9)
  let h11 := C (fun (x : ¬p437 s) => q953 s x (q23 s (C (fun (x : ¬p337 s) => q407 s x h9))))
  let h12 := fun (x : p256 s) => q1058 s x (C (q418 s (q27 s h10))) h7 a1 a4 h6
  let h13 := C (fun (x : ¬p1167 s) => q734 s x (q712 s a2 h12))
  let h14 := q789 s a3 (q480 s (fun (x : p476 s) => q205 s x h13))
  let h15 := q524 s (q62 s (C (fun (x : ¬p335 s) => q945 s x h8))) (fun (x : p76 s) => q1055 s h9 h7 a1 a4 h6 a2 x a5 a3)
  let h16 := C (fun (x : ¬p737 s) => q925 s x h2 (C (fun (x : ¬p142 s) => q693 s (fun (x : p776 s) => q298 s x h13) x h5)))
  let h17 := q417 s (q26 s (C (fun (x : ¬p338 s) => q414 s x h9))) h14
  q322 s h16 h0 (C (q992 s (q22 s h10))) h11 (C (fun (x : ¬p432 s) => q347 s x h17)) (C (fun (x : ¬p531 s) => q923 s x h15))
private theorem q1060 (s : Local) : p543 s → ¬p1225 s → ¬p468 s → ¬p1045 s → ¬p1156 s → ¬p16 s → ¬p1242 s → p247 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  let h0 := q623 s (q219 s a0)
  let h1 := C (fun (x : ¬p1251 s) => q815 s x (q576 s a1 (q848 s a6 h0)))
  let h2 := q618 s (q218 s a0)
  let h3 := fun (x : p243 s) => q1050 s a4 a3 a1 a2 h2 h0 a5 x (q243 s (C (fun (x : ¬p1142 s) => q846 s x h2 a7)))
  q204 s h1 (C (fun (x : ¬p1115 s) => q465 s x h3))
private theorem q1061 (s : Local) : ¬p277 s → ¬p1221 s → ¬p25 s → ¬p1225 s → False := fun a0 a1 a2 a3 =>
  let h0 := fun (x : p351 s) => q44 s x (C (fun (x : ¬p1215 s) => q473 s x (q773 s a1 a0)))
  let h1 := fun (x : p385 s) => q121 s x (C (fun (x : ¬p1258 s) => q728 s x (q576 s a3 a0)))
  q448 s h0 (q726 s h1 a2)
private theorem q1062 (s : Local) : ¬p1225 s → ¬p565 s → ¬p16 s → ¬p1045 s → ¬p1156 s → ¬p1145 s → ¬p136 s → ¬p1232 s → ¬p25 s → ¬p468 s → ¬p1132 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
  let h0 := C (q711 s a4)
  let h1 := q828 s a10
  let h2 := C (fun (x : ¬p247 s) => q572 s (q253 s (C (q1010 s a0))) x h0)
  let h3 := C (q707 s (q303 s (C (q1006 s a4))))
  let h4 := C (fun (x : ¬p223 s) => q676 s a3 x h3)
  let h5 := fun (x : p1242 s) => q246 s x (C (fun (x : ¬p1124 s) => q558 s x h1 (C (fun (x : ¬p253 s) => q681 s a5 x h0))))
  let h6 := q271 s (C (fun (x : ¬p1143 s) => q865 s x (C (fun (x : ¬p251 s) => q827 s a10 x h2))))
  let h7 := fun (x : p1131 s) => q181 s x (C (fun (x : ¬p1013 s) => q406 s x (C (fun (x : ¬p221 s) => q614 s h6 x h4))))
  let h8 := C (fun (x : ¬p1112 s) => q369 s x (q802 s h7) h2)
  let h9 := C (fun (x : ¬p281 s) => q829 s a7 x (C (fun (x : ¬p277 s) => q1061 s x (fun (x : p1221 s) => q168 s x h8) a8 a0)))
  let h10 := C (fun (x : ¬p352 s) => q564 s x a2 (C (q342 s (fun (x : p321 s) => q12 s x h8))))
  let h11 := q618 s (q273 s (C (fun (x : ¬p1243 s) => q868 s x h9)))
  let h12 := C (fun (x : ¬p218 s) => q556 s (q243 s (C (fun (x : ¬p1142 s) => q846 s x h11 h2))) x h4)
  let h13 := C (q517 s (q217 s (C (fun (x : ¬p1032 s) => q826 s x h12))))
  let h14 := q768 s (fun (x : p1121 s) => q165 s x (C (fun (x : ¬p1012 s) => q363 s x h12))) h1
  let h15 := fun (x : p60 s) => q1046 s h11 (C (fun (x : ¬p752 s) => q934 s x a6 h13)) h10 (C (q520 s (fun (x : p543 s) => q1060 s x a0 a9 a3 a4 a2 h5 h2))) x a2 a1 a3 a4 h2 a5
  let h16 := q816 s (fun (x : p1251 s) => q204 s x (C (fun (x : ¬p1115 s) => q466 s x h14 h0))) (q577 s a0 (q830 s a7))
  q384 s (fun (x : p1210 s) => q17 s x (C (fun (x : ¬p501 s) => q348 s x h15))) h16
private theorem q1063 (s : Local) : ¬p256 s → p1023 s → ¬p16 s → ¬p1045 s → ¬p1156 s → ¬p1145 s → ¬p468 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := fun (x : p1232 s) => q230 s x a1
  let h1 := C (q960 s a6)
  let h2 := q712 s a4 a0
  let h3 := fun (x : p368 s) => q47 s x h1
  let h4 := C (fun (x : ¬p1167 s) => q734 s x h2)
  let h5 := C (q707 s (q303 s (C (q1006 s a4))))
  let h6 := C (q486 s h3)
  let h7 := fun (x : p376 s) => q122 s x h4
  let h8 := C (q739 s (q124 s (C (fun (x : ¬p1160 s) => q738 s x h2))))
  let h9 := C (fun (x : ¬p356 s) => q453 s x a2 h6)
  let h10 := q789 s a6 (q480 s (fun (x : p476 s) => q205 s x h4))
  let h11 := C (fun (x : ¬p292 s) => q914 s (fun (x : p1276 s) => q311 s x h4) x (C (q747 s (q208 s h1))))
  let h12 := q673 s (q110 s h9) (q694 s (fun (x : p776 s) => q298 s x h4))
  let h13 := C (fun (x : ¬p327 s) => q364 s x (q516 s (fun (x : p332 s) => q64 s x a1)) (C (fun (x : ¬p22 s) => q731 s h7 x h6)))
  let h14 := C (fun (x : ¬p112 s) => q650 s (fun (x : p676 s) => q283 s x h4) x (C (q632 s (q97 s h9))))
  let h15 := C (fun (x : ¬p1225 s) => q1062 s x (q74 s h9) a2 a3 a4 a5 h12 h0 (q487 s h3 (q733 s h7)) a6 (fun (x : p1132 s) => q229 s x a1))
  let h16 := q564 s (fun (x : p352 s) => q78 s x h15) a2
  let h17 := C (fun (x : ¬p321 s) => q342 s x h16)
  let h18 := C (fun (x : ¬p429 s) => q950 s x (q16 s (C (fun (x : ¬p329 s) => q382 s x h16))))
  let h19 := q363 s (q11 s h17)
  let h20 := q962 s (q13 s (C (fun (x : ¬p328 s) => q372 s x h16))) h10
  let h21 := C (fun (x : ¬p627 s) => q921 s x (q344 s (q5 s h17)) h14)
  let h22 := fun (x : p1029 s) => q317 s h21 a1 x (C (fun (x : ¬p1227 s) => q596 s x (q830 s h0) h11)) (C (q1008 s (q14 s h17))) h18
  let h23 := q531 s (fun (x : p1020 s) => q318 s h21 a1 x h13 h17 (C (fun (x : ¬p420 s) => q919 s x h20))) h19
  let h24 := q132 s (C (fun (x : ¬p1090 s) => q754 s x (q840 s h22 h19) h8))
  q119 s (C (fun (x : ¬p1150 s) => q715 s x a0 (C (q507 s h24)))) (C (fun (x : ¬p1005 s) => q722 s x h23 h5))
private theorem q1064 (s : Local) : p1254 s → ¬p1156 s → ¬p16 s → ¬p468 s → False := fun a0 a1 a2 a3 =>
  let h0 := q297 s a0
  let h1 := q296 s a0
  let h2 := C (q707 s (q303 s (C (q1006 s a1))))
  let h3 := C (fun (x : ¬p223 s) => q676 s h1 x h2)
  let h4 := C (fun (x : ¬p12 s) => q1052 s x (C (fun (x : ¬p253 s) => q681 s h0 x (C (q711 s a1)))) (C (q675 s h1)))
  let h5 := q689 s (q115 s (C (fun (x : ¬p354 s) => q668 s x a2 h4)))
  let h6 := C (fun (x : ¬p1023 s) => q1059 s x h3 a1 a3 h0 a2 (C (q669 s (q292 s a0))) h5)
  let h7 := C (fun (x : ¬p256 s) => q1063 s x h6 a2 h1 a1 h0 a3)
  let h8 := C (fun (x : ¬p353 s) => q627 s x a2 (C (q514 s (fun (x : p332 s) => q64 s x h6))))
  let h9 := fun (x : p1243 s) => q273 s x (C (fun (x : ¬p1134 s) => q618 s x (C (fun (x : ¬p254 s) => q682 s h0 x h7))))
  let h10 := C (fun (x : ¬p1125 s) => q573 s x (q828 s (fun (x : p1132 s) => q229 s x h6)) h7)
  let h11 := C (fun (x : ¬p1143 s) => q865 s x (C (fun (x : ¬p251 s) => q642 s (q100 s h8) x h7)))
  let h12 := C (fun (x : ¬p321 s) => q342 s x (q564 s (fun (x : p352 s) => q77 s x h10) a2))
  let h13 := C (fun (x : ¬p1013 s) => q406 s x (C (fun (x : ¬p221 s) => q614 s (q271 s h11) x h3)))
  let h14 := C (fun (x : ¬p1115 s) => q467 s x (q802 s (fun (x : p1131 s) => q181 s x h13)) h7)
  q816 s (fun (x : p1251 s) => q204 s x h14) (q645 s (q101 s h8) (q868 s h9)) (C (q376 s (q14 s h12)))
private theorem q1065 (s : Local) : p345 s → ¬p443 s → ¬p283 s → ¬p1131 s → False := q1064 (mirror (rotate s 0))
private theorem q1066 (s : Local) : ¬p1165 s → ¬p1156 s → False := fun a0 a1 =>
  q1006 s a1 a0
private theorem q1067 (s : Local) : ¬p12 s → p223 s → p192 s → False := fun a0 a1 a2 =>
  let h0 := C (fun (x : ¬p218 s) => q556 s (q70 s (C (fun (x : ¬p342 s) => q545 s x a0))) x a1)
  let h1 := C (fun (x : ¬p215 s) => q439 s (q32 s (C (fun (x : ¬p341 s) => q425 s x a0))) x a1)
  let h2 := q358 s (q160 s (C (fun (x : ¬p1021 s) => q766 s x h1)))
  let h3 := C (fun (x : ¬p190 s) => q610 s (q91 s (C (fun (x : ¬p343 s) => q601 s x a0))) x a2)
  q526 s (q225 s (C (fun (x : ¬p1032 s) => q826 s x h0))) h2 h3
private theorem q1068 (s : Local) : ¬p177 s → p88 s → p57 s → False := q1067 (rotate s 5)
private theorem q1069 (s : Local) : ¬p1156 s → ¬p16 s → ¬p1045 s → ¬p468 s → False := fun a0 a1 a2 a3 =>
  let h0 := C (q669 s (q288 s (C (q998 s a2))))
  let h1 := C (q707 s (q303 s (C (q1006 s a0))))
  let h2 := fun (x : p354 s) => q115 s x (C (fun (x : ¬p1245 s) => q1015 s x (fun (x : p1254 s) => q1064 s x a0 a1 a3)))
  q1067 s (q668 s h2 a1) (C (fun (x : ¬p223 s) => q676 s a2 x h1)) h0
private theorem q1070 (s : Local) : ¬p823 s → ¬p217 s → ¬p712 s → ¬p1135 s → False := q1069 (rotate s 7)
private theorem q1071 (s : Local) : ¬p554 s → ¬p16 s → ¬p665 s → ¬p1242 s → False := q1069 (mirror (rotate s 1))
private theorem q1072 (s : Local) : ¬p1225 s → p256 s → ¬p16 s → p223 s → ¬p1145 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := q253 s (C (q1010 s a0))
  let h1 := q229 s (C (fun (x : ¬p1132 s) => q828 s x (C (fun (x : ¬p248 s) => q573 s h0 x a1))))
  let h2 := fun (x : p331 s) => q27 s x (C (fun (x : ¬p1213 s) => q418 s x (fun (x : p273 s) => q1058 s a1 x a0 a3 a4 h0)))
  let h3 := fun (x : p1143 s) => q271 s x (C (fun (x : ¬p1034 s) => q614 s x (q530 s h1) a3))
  let h4 := q100 s (C (fun (x : ¬p353 s) => q627 s x a2 (C (q385 s h2))))
  q865 s h3 (C (fun (x : ¬p251 s) => q642 s h4 x a1))
private theorem q1073 (s : Local) : ¬p485 s → p76 s → ¬p16 s → p109 s → ¬p565 s → False := q1072 (mirror (rotate s 1))
private theorem q1074 (s : Local) : p353 s → p256 s → p223 s → p273 s → ¬p281 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (fun (x : ¬p1251 s) => q816 s x (q645 s (q101 s a0) a4) a3)
  let h1 := C (fun (x : ¬p1131 s) => q802 s x (C (fun (x : ¬p245 s) => q467 s (q204 s h0) x a1)))
  let h2 := C (fun (x : ¬p1143 s) => q865 s x (C (fun (x : ¬p251 s) => q642 s (q100 s a0) x a1)))
  let h3 := C (fun (x : ¬p1013 s) => q406 s x (C (fun (x : ¬p221 s) => q614 s (q271 s h2) x a2)))
  q181 s h1 h3
private theorem q1075 (s : Local) : p1131 s → p190 s → p157 s → p237 s → ¬p215 s → False := q1074 (rotate s 8)
private theorem q1076 (s : Local) : p256 s → p192 s → ¬p16 s → ¬p287 s → p225 s → ¬p468 s → p223 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := q113 s (C (fun (x : ¬p354 s) => q668 s x a2 (C (fun (x : ¬p12 s) => q1067 s x a6 a1))))
  let h1 := q564 s (fun (x : p352 s) => q78 s x (C (fun (x : ¬p1225 s) => q1072 s x a0 a2 a6 h0))) a2
  let h2 := C (q376 s (q14 s (C (fun (x : ¬p321 s) => q342 s x h1))))
  let h3 := fun (x : p1243 s) => q273 s x (C (fun (x : ¬p1134 s) => q618 s x (C (fun (x : ¬p254 s) => q682 s h0 x a0))))
  let h4 := q627 s (fun (x : p353 s) => q1074 s x a0 a6 h2 (q868 s h3)) a2
  q1054 s h1 a1 a2 a3 a4 (q64 s (C (fun (x : ¬p332 s) => q514 s x h4))) a5
private theorem q1077 (s : Local) : p1032 s → p454 s → p1151 s → p1156 s → p458 s → ¬p935 s → ¬p712 s → ¬p188 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  let h0 := q630 s a5 (q526 s (q225 s a0) a7)
  let h1 := C (fun (x : ¬p124 s) => q351 s a6 x (C (q517 s (q217 s a0))))
  let h2 := C (fun (x : ¬p751 s) => q933 s x (q674 s (fun (x : p765 s) => q289 s x a3)) h1)
  q332 s (C (fun (x : ¬p958 s) => q935 s x h0)) a3 a2 a4 a1 h2
private theorem q1078 (s : Local) : ¬p281 s → p273 s → p1156 s → ¬p945 s → p217 s → ¬p935 s → ¬p56 s → p282 s → ¬p1225 s → ¬p1232 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
  let h0 := q829 s a9 a0
  let h1 := q576 s a8 h0
  let h2 := C (fun (x : ¬p1221 s) => q773 s x h0 a1)
  let h3 := q153 s h2
  let h4 := C (q354 s (fun (x : p442 s) => q152 s x (C (fun (x : ¬p1224 s) => q561 s x h0 a7))))
  let h5 := fun (x : p485 s) => q203 s x (C (fun (x : ¬p1258 s) => q728 s x h1))
  let h6 := C (fun (x : ¬p1031 s) => q799 s x (C (fun (x : ¬p215 s) => q362 s (q166 s h2) x a4)))
  let h7 := C (q1003 s (q204 s (C (fun (x : ¬p1251 s) => q815 s x h1))))
  let h8 := C (fun (x : ¬p454 s) => q428 s x (q471 s h5 a6) h4)
  let h9 := C (q935 s (fun (x : p958 s) => q1030 s h1 (C (q350 s h3)) h8 h7 x a2))
  let h10 := fun (x : p1032 s) => q1077 s x h8 h7 a2 (C (fun (x : ¬p458 s) => q959 s x h5)) a5 h3 (q358 s (q163 s h2))
  let h11 := q267 s (C (fun (x : ¬p1043 s) => q861 s x (C (fun (x : ¬p221 s) => q825 s h10 x a4))))
  q611 s h11 (q401 s (q178 s h6)) (C (fun (x : ¬p193 s) => q670 s a3 x h9))
private theorem q1079 (s : Local) : ¬p218 s → p187 s → p225 s → ¬p1125 s → p217 s → ¬p254 s → p214 s → p223 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  let h0 := C (fun (x : ¬p185 s) => q357 s (q160 s (C (fun (x : ¬p1021 s) => q765 s x a0 a6))) x a1)
  let h1 := q793 s (q207 s (C (fun (x : ¬p991 s) => q817 s x h0)))
  let h2 := q846 s (fun (x : p1142 s) => q243 s x (C (fun (x : ¬p1024 s) => q556 s x a0 a7))) a5
  let h3 := q119 s (C (fun (x : ¬p1150 s) => q714 s x (q572 s a3 h2)))
  let h4 := q132 s (C (fun (x : ¬p1090 s) => q755 s x h1 (C (fun (x : ¬p211 s) => q722 s h3 x a2))))
  let h5 := q367 s (fun (x : p1010 s) => q46 s x (C (fun (x : ¬p901 s) => q482 s x h0)))
  let h6 := q537 s (fun (x : p1120 s) => q84 s x (C (fun (x : ¬p1002 s) => q593 s x h5 a4))) h2
  q507 s h4 h6
private theorem q1080 (s : Local) : p273 s → ¬p248 s → p225 s → p223 s → p1156 s → ¬p945 s → ¬p935 s → ¬p56 s → ¬p16 s → ¬p1225 s → ¬p1232 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
  let h0 := C (q669 s a5)
  let h1 := C (q1010 s a9)
  let h2 := C (fun (x : ¬p1251 s) => q816 s x (q577 s a9 (q830 s a10)) a0)
  let h3 := C (fun (x : ¬p217 s) => q570 s (q252 s h1) x a2)
  let h4 := q115 s (C (fun (x : ¬p354 s) => q668 s x a8 (C (fun (x : ¬p12 s) => q1067 s x a3 h0))))
  let h5 := C (fun (x : ¬p214 s) => q460 s (q202 s h2) x a2)
  let h6 := C (fun (x : ¬p1243 s) => q868 s x (C (fun (x : ¬p281 s) => q1078 s x a0 a4 a5 h3 a6 a7 (C (q687 s h4)) a9 a10)))
  let h7 := C (fun (x : ¬p1042 s) => q844 s x (q615 s (q272 s h6)) h3)
  let h8 := C (fun (x : ¬p218 s) => q1079 s x (C (fun (x : ¬p187 s) => q551 s (q238 s h7) x h0)) a2 (q253 s h1) h3 (q618 s (q273 s h6)) h5 a3)
  let h9 := q768 s (fun (x : p1121 s) => q165 s x (C (fun (x : ¬p1012 s) => q363 s x h8))) a1
  let h10 := C (fun (x : ¬p1150 s) => q714 s x (q466 s (q204 s h2) h9))
  let h11 := C (fun (x : ¬p188 s) => q526 s (q225 s (C (fun (x : ¬p1032 s) => q826 s x h8))) x (C (fun (x : ¬p190 s) => q610 s (q269 s h6) x h0)))
  let h12 := q841 s (q257 s (C (fun (x : ¬p992 s) => q855 s x h11)))
  let h13 := q532 s (fun (x : p1020 s) => q80 s x (C (fun (x : ¬p902 s) => q583 s x h11)))
  let h14 := q375 s (fun (x : p1110 s) => q51 s x (C (fun (x : ¬p1001 s) => q500 s x h13 h5))) h9
  let h15 := C (fun (x : ¬p1090 s) => q755 s x h12 (C (fun (x : ¬p211 s) => q722 s (q119 s h10) x a2)))
  q132 s h15 (C (fun (x : ¬p1109 s) => q507 s x h14))
private theorem q1081 (s : Local) : ¬p285 s → p454 s → p352 s → p1156 s → ¬p185 s → ¬p218 s → p225 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (fun (x : ¬p1251 s) => q815 s x a0)
  let h1 := C (fun (x : ¬p1021 s) => q765 s x a5 (C (fun (x : ¬p214 s) => q460 s (q202 s h0) x a6)))
  let h2 := q565 s (q73 s a2) (q357 s (q160 s h1) a4)
  q1030 s a0 (C (q350 s (q150 s h1))) a1 (C (q1003 s (q204 s h0))) (C (fun (x : ¬p958 s) => q935 s x h2)) a3
private theorem q1082 (s : Local) : ¬p218 s → ¬p1232 s → p223 s → p192 s → p225 s → p352 s → ¬p46 s → p1156 s → ¬p185 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
  let h0 := q77 s a5
  let h1 := C (fun (x : ¬p1024 s) => q556 s x a0 a2)
  let h2 := C (fun (x : ¬p454 s) => q428 s x a6 (C (q354 s (fun (x : p442 s) => q149 s x h1))))
  let h3 := C (fun (x : ¬p281 s) => q829 s a1 x (C (fun (x : ¬p277 s) => q576 s (q78 s a5) x (C (fun (x : ¬p285 s) => q1081 s x h2 a5 a7 a8 a0 a4)))))
  let h4 := C (fun (x : ¬p1243 s) => q868 s x h3)
  let h5 := q618 s (q273 s h4)
  let h6 := q572 s h0 (q846 s (fun (x : p1142 s) => q243 s x h1) h5)
  let h7 := C (fun (x : ¬p217 s) => q570 s (q75 s a5) x a4)
  let h8 := C (fun (x : ¬p1042 s) => q844 s x (q615 s (q272 s h4)) h7)
  let h9 := fun (x : p214 s) => q1079 s a0 (C (fun (x : ¬p187 s) => q551 s (q238 s h8) x a3)) a4 h0 h7 h5 x a2
  q460 s (q200 s (C (fun (x : ¬p1151 s) => q811 s x h6))) h9 a4
private theorem q1083 (s : Local) : p1023 s → ¬p1225 s → ¬p945 s → p223 s → p225 s → ¬p16 s → ¬p256 s → ¬p56 s → p1156 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
  let h0 := C (q669 s a2)
  let h1 := fun (x : p1232 s) => q230 s x a0
  let h2 := q828 s (fun (x : p1132 s) => q229 s x a0)
  let h3 := C (fun (x : ¬p353 s) => q627 s x a5 (C (q514 s (fun (x : p332 s) => q64 s x a0))))
  let h4 := fun (x : p273 s) => q1080 s x h2 a4 a3 a8 a2 (q96 s h3) a7 a5 a1 h1
  let h5 := C (fun (x : ¬p1210 s) => q384 s x h4)
  let h6 := C (fun (x : ¬p1218 s) => q506 s x h4)
  let h7 := q58 s h5
  let h8 := q449 s (fun (x : p351 s) => q44 s x (C (fun (x : ¬p1215 s) => q473 s x h4))) a5
  let h9 := C (q342 s (fun (x : p321 s) => q14 s x (C (fun (x : ¬p1212 s) => q376 s x h4))))
  let h10 := C (fun (x : ¬p358 s) => q468 s x a5 (C (q505 s (fun (x : p381 s) => q55 s x h6))))
  let h11 := C (fun (x : ¬p1014 s) => q439 s x (q501 s (q54 s h5)) a3)
  let h12 := C (fun (x : ¬p218 s) => q1082 s x h1 a3 h0 a4 (C (fun (x : ¬p352 s) => q564 s x a5 h9)) (q471 s (q43 s h10) a7) a8 (q482 s (q49 s h5)))
  let h13 := q527 s (q225 s (C (fun (x : ¬p1032 s) => q826 s x h12)))
  let h14 := q267 s (C (fun (x : ¬p1043 s) => q861 s x (C (q995 s a0 h12))))
  let h15 := q538 s (fun (x : p1120 s) => q84 s x (C (fun (x : ¬p1002 s) => q594 s x h12))) h2
  let h16 := C (fun (x : ¬p958 s) => q935 s x (q670 s a2 (q611 s h14 h13)))
  let h17 := fun (x : p718 s) => q315 s x (C (fun (x : ¬p1114 s) => q1002 s x (fun (x : p1141 s) => q191 s x h11))) (C (fun (x : ¬p1119 s) => q794 s x (q513 s h7 h15))) h6 h5 (C (fun (x : ¬p319 s) => q917 s x h8))
  let h18 := C (fun (x : ¬p750 s) => q931 s x (q674 s (fun (x : p765 s) => q289 s x a8)) (C (fun (x : ¬p121 s) => q430 s (q38 s h5) x (C (q979 s h17)))))
  q331 s h16 a8 (C (fun (x : ¬p1150 s) => q715 s x a6 (C (q512 s h7)))) h10 (C (fun (x : ¬p354 s) => q668 s x a5 (C (fun (x : ¬p12 s) => q1067 s x a3 h0)))) h18
private theorem q1084 (s : Local) : ¬p1032 s → ¬p1023 s → False := fun a0 a1 =>
  q994 s a1 a0
private theorem q1085 (s : Local) : ¬p46 s → ¬p924 s → p1034 s → ¬p131 s → ¬p1013 s → ¬p945 s → p1156 s → p1151 s → p123 s → p75 s → p57 s → p54 s → ¬p453 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
  let h0 := C (fun (x : ¬p458 s) => q784 s x a0 a11)
  let h1 := q398 s a12 a0
  let h2 := q186 s h0
  let h3 := C (fun (x : ¬p454 s) => q428 s x a0 (C (q391 s (fun (x : p443 s) => q171 s x a2))))
  let h4 := C (fun (x : ¬p88 s) => q579 s (q159 s (C (fun (x : ¬p459 s) => q786 s x a0 a10))) x a9)
  let h5 := C (fun (x : ¬p751 s) => q932 s x (fun (x : p136 s) => q1045 s x h4 (fun (x : p765 s) => q289 s x a6) h2) a8)
  let h6 := q936 s (fun (x : p958 s) => q332 s x a6 a7 h0 h3 h5) (q671 s a5 (q553 s a1))
  let h7 := C (fun (x : ¬p987 s) => q736 s x h6)
  let h8 := q575 s (q157 s h0) (q839 s (fun (x : p578 s) => q255 s x h7))
  let h9 := C (fun (x : ¬p737 s) => q925 s x a3 (C (fun (x : ¬p142 s) => q892 s (fun (x : p778 s) => q299 s x h7) x (C (q684 s h2)))))
  let h10 := q524 s (q139 s (C (fun (x : ¬p435 s) => q952 s x a12))) h8
  q322 s h9 a2 (C (q992 s a4)) (C (fun (x : ¬p437 s) => q764 s x h1)) (C (fun (x : ¬p432 s) => q347 s x h1)) (C (fun (x : ¬p531 s) => q923 s x h10))
private theorem q1086 (s : Local) : p218 s → ¬p1013 s → ¬p16 s → p1034 s → ¬p1213 s → ¬p56 s → p332 s → ¬p945 s → p1156 s → p1151 s → p123 s → p75 s → p57 s → p54 s → ¬p453 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
  let h0 := q519 s (q59 s a6)
  let h1 := q775 s (fun (x : p1221 s) => q166 s x (C (fun (x : ¬p1012 s) => q363 s x a0)))
  let h2 := q399 s a14 (q458 s (fun (x : p465 s) => q195 s x a8))
  let h3 := C (fun (x : ¬p46 s) => q1085 s x (q238 s (C (fun (x : ¬p1042 s) => q845 s x a0))) a3 h0 a1 a7 a8 a9 a10 a11 a12 a13 a14)
  let h4 := q468 s (fun (x : p358 s) => q43 s x (C (fun (x : ¬p485 s) => q471 s x a5 h3))) a2
  let h5 := C (q665 s (q108 s (C (fun (x : ¬p383 s) => q664 s x h4))))
  let h6 := C (q752 s (q131 s (C (fun (x : ¬p387 s) => q751 s x h4))))
  let h7 := C (q756 s (q133 s (C (fun (x : ¬p389 s) => q508 s x h4))))
  let h8 := C (fun (x : ¬p1237 s) => q663 s x (q420 s a4 h1) h6)
  let h9 := C (fun (x : ¬p357 s) => q461 s x a2 (C (q658 s (fun (x : p373 s) => q107 s x h8))))
  let h10 := C (fun (x : ¬p467 s) => q788 s x (C (fun (x : ¬p53 s) => q463 s (q41 s h9) x h3)))
  let h11 := C (fun (x : ¬p1039 s) => q873 s x (fun (x : p220 s) => q1035 s x (C (q669 s a7)) (q63 s a6) (C (fun (x : ¬p274 s) => q419 s a4 x h5)) (q64 s a6) a1) h7)
  let h12 := C (fun (x : ¬p142 s) => q693 s (q188 s h10) x (C (q672 s (fun (x : p765 s) => q289 s x a8))))
  q321 s (C (fun (x : ¬p737 s) => q925 s x h0 h12)) a3 h11 h8 (C (q1009 s a4)) (C (fun (x : ¬p439 s) => q771 s x h2 a12))
private theorem q1087 (s : Local) : ¬p353 s → ¬p1225 s → ¬p256 s → p225 s → p223 s → ¬p16 s → ¬p56 s → ¬p945 s → p1156 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
  let h0 := q627 s a0 a5
  let h1 := fun (x : p1023 s) => q1083 s x a1 a7 a4 a3 a5 a2 a6 a8
  let h2 := C (fun (x : ¬p335 s) => q945 s x a0)
  let h3 := C (fun (x : ¬p332 s) => q514 s x h0)
  let h4 := C (fun (x : ¬p331 s) => q385 s x h0)
  let h5 := C (fun (x : ¬p1034 s) => q614 s x (q530 s h1) a4)
  let h6 := q27 s h4
  let h7 := q28 s (C (fun (x : ¬p339 s) => q422 s x h0))
  let h8 := C (q416 s (q26 s (C (fun (x : ¬p338 s) => q414 s x h0))))
  let h9 := C (fun (x : ¬p1151 s) => q812 s x a2 (C (q409 s (q24 s h4))))
  let h10 := fun (x : p218 s) => q1086 s x (q22 s h4) a5 h5 h6 a6 h3 a7 a8 h9 (C (q387 s (q18 s h4))) (C (q523 s (q62 s h2))) (C (q423 s h7)) h8 (q20 s h2)
  let h11 := fun (x : p1153 s) => q279 s x (C (fun (x : ¬p1035 s) => q636 s x (q529 s h1 h10) a3))
  let h12 := q877 s h11 a2
  let h13 := C (fun (x : ¬p1137 s) => q659 s x h12)
  let h14 := C (fun (x : ¬p1021 s) => q765 s x h10 (C (fun (x : ¬p214 s) => q460 s (q200 s h9) x a3)))
  let h15 := C (fun (x : ¬p1039 s) => q997 s x (fun (x : p1093 s) => q286 s x (C (fun (x : ¬p1139 s) => q874 s x h12))))
  let h16 := C (fun (x : ¬p357 s) => q461 s x a5 (C (q658 s (fun (x : p373 s) => q105 s x h13))))
  let h17 := q518 s (q59 s h3) (q352 s (q150 s h14))
  let h18 := C (fun (x : ¬p737 s) => q981 s x h17 (C (q678 s (q112 s h16))))
  q321 s h18 h5 h15 (C (fun (x : ¬p1237 s) => q1013 s x (fun (x : p1273 s) => q287 s x h13))) (C (q1009 s h6)) (C (fun (x : ¬p439 s) => q954 s x h7))
private theorem q1088 (s : Local) : p331 s → p279 s → p192 s → p220 s → ¬p1023 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (fun (x : ¬p923 s) => q1035 s a3 a2 x (C (fun (x : ¬p274 s) => q419 s (q27 s a0) x a1)) a4 (q22 s a0))
  q225 s (C (fun (x : ¬p1032 s) => q1084 s x a4)) h0
private theorem q1089 (s : Local) : p1157 s → p285 s → p72 s → p46 s → ¬p465 s → False := q1088 (mirror (rotate s 9))
private theorem q1090 (s : Local) : p215 s → ¬p1135 s → p225 s → p220 s → p1156 s → ¬p945 s → p217 s → ¬p281 s → ¬p56 s → p282 s → ¬p1225 s → ¬p935 s → ¬p923 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
  let h0 := q160 s (C (fun (x : ¬p1021 s) => q766 s x a0))
  let h1 := C (fun (x : ¬p185 s) => q357 s h0 x (C (fun (x : ¬p187 s) => q525 s a12 x (C (q629 s a11)))))
  let h2 := q367 s (fun (x : p1010 s) => q46 s x (C (fun (x : ¬p901 s) => q482 s x h1)))
  let h3 := C (q384 s (fun (x : p1210 s) => q54 s x (C (fun (x : ¬p1001 s) => q501 s x a0))))
  let h4 := C (fun (x : ¬p934 s) => q610 s x (q526 s a12 (q358 s h0)) (C (q669 s a5)))
  let h5 := C (fun (x : ¬p1024 s) => q557 s x (C (fun (x : ¬p224 s) => q860 s (fun (x : p1043 s) => q267 s x h4) x a3)))
  let h6 := q534 s (q231 s (C (q1078 s a7 h3 a4 a5 a6 a11 a8 a9 a10))) (q847 s (fun (x : p1142 s) => q243 s x h5))
  let h7 := q619 s (fun (x : p1130 s) => q106 s x (C (fun (x : ¬p1003 s) => q662 s x h2 a3))) h6
  let h8 := q793 s (q207 s (C (fun (x : ¬p991 s) => q817 s x h1)))
  let h9 := q119 s (C (fun (x : ¬p1150 s) => q714 s x (q641 s a1 h6)))
  q755 s (fun (x : p1090 s) => q132 s x (C (fun (x : ¬p1109 s) => q507 s x h7))) h8 (C (fun (x : ¬p211 s) => q722 s h9 x a2))
private theorem q1091 (s : Local) : p1031 s → p1150 s → p358 s → p354 s → p1156 s → ¬p935 s → ¬p701 s → ¬p185 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  let h0 := q630 s a5 (q400 s (q178 s a0) a7)
  let h1 := C (fun (x : ¬p121 s) => q430 s a6 x (C (q387 s (q172 s a0))))
  let h2 := C (fun (x : ¬p750 s) => q931 s x (q686 s (q114 s a2)) h1)
  q331 s (C (fun (x : ¬p958 s) => q935 s x h0)) a4 a1 a2 a3 h2
private theorem q1092 (s : Local) : ¬p273 s → p1114 s → ¬p1225 s → ¬p256 s → p225 s → ¬p221 s → p354 s → p1156 s → ¬p935 s → ¬p16 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
  let h0 := C (fun (x : ¬p1218 s) => q506 s x a0)
  let h1 := C (fun (x : ¬p1210 s) => q384 s x a0)
  let h2 := C (fun (x : ¬p1217 s) => q502 s x a0)
  let h3 := q38 s h1
  let h4 := C (fun (x : ¬p217 s) => q570 s (q252 s (C (q1010 s a2))) x a4)
  let h5 := q449 s (fun (x : p351 s) => q44 s x (C (fun (x : ¬p1215 s) => q473 s x a0))) a9
  let h6 := C (fun (x : ¬p358 s) => q468 s x a9 (C (q505 s (fun (x : p381 s) => q55 s x h0))))
  let h7 := C (fun (x : ¬p319 s) => q917 s x h5)
  let h8 := C (fun (x : ¬p357 s) => q461 s x a9 (C (q492 s (fun (x : p371 s) => q52 s x h2))))
  let h9 := C (fun (x : ¬p1150 s) => q715 s x a3 (C (q512 s (q58 s h1))))
  let h10 := C (fun (x : ¬p1012 s) => q362 s x (q501 s (q54 s h1)) h4)
  let h11 := fun (x : p1031 s) => q1091 s x h9 h6 a6 a7 a8 h3 (q482 s (q49 s h1))
  let h12 := fun (x : p1151 s) => q200 s x (C (fun (x : ¬p1015 s) => q460 s x (q798 s h11 a5) a4))
  let h13 := C (fun (x : ¬p1119 s) => q794 s x (q812 s h12 a3))
  let h14 := fun (x : p517 s) => q313 s x h10 (C (fun (x : ¬p1019 s) => q993 s x (fun (x : p1091 s) => q212 s x h13))) h2 h1 h7
  let h15 := C (fun (x : ¬p787 s) => q703 s x (q780 s (fun (x : p718 s) => q315 s x a1 h13 h0 h1 h7) (q431 s h3)) (C (q678 s (q112 s h8))))
  let h16 := q965 s h14 (q349 s (q17 s h1))
  q838 s (fun (x : p578 s) => q242 s x h15) h16 (C (q972 s (q1021 s h6)))
private theorem q1093 (s : Local) : ¬p1225 s → p225 s → p1156 s → ¬p945 s → ¬p16 s → ¬p468 s → p223 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (q669 s a3)
  let h1 := fun (x : p256 s) => q1076 s x h0 a4 (q578 s a0) a1 a5 a6
  let h2 := q790 s a5
  let h3 := fun (x : p1023 s) => q1083 s x a0 a3 a6 a1 a4 h1 h2 a2
  let h4 := q530 s h3
  let h5 := C (fun (x : ¬p1034 s) => q614 s x h4 a6)
  let h6 := q868 s (fun (x : p1243 s) => q272 s x h5)
  let h7 := C (fun (x : ¬p353 s) => q1087 s x a0 h1 a1 a6 a4 h2 a3 a2)
  let h8 := q100 s h7
  let h9 := q98 s h7
  let h10 := C (fun (x : ¬p220 s) => q636 s h9 x a1)
  let h11 := C (fun (x : ¬p217 s) => q528 s h3 x (C (q635 s h9)))
  let h12 := C (fun (x : ¬p354 s) => q668 s x a4 (C (fun (x : ¬p12 s) => q1067 s x a6 h0)))
  let h13 := C (q687 s (q115 s h12))
  let h14 := q96 s h7
  let h15 := fun (x : p215 s) => q1090 s x h8 a1 h10 a2 a3 h11 h6 h2 h13 a0 h14 (q225 s (C (fun (x : ¬p1032 s) => q1084 s x h3)))
  let h16 := fun (x : p1131 s) => q181 s x (C (fun (x : ¬p1013 s) => q405 s x h15 h10))
  let h17 := fun (x : p1143 s) => q271 s x h5
  let h18 := fun (x : p1121 s) => q165 s x (C (fun (x : ¬p1012 s) => q363 s x (C (fun (x : ¬p218 s) => q529 s h3 x h10))))
  let h19 := C (fun (x : ¬p1114 s) => q442 s x (q769 s h18) (C (fun (x : ¬p253 s) => q863 s h17 x (C (q640 s h8)))))
  let h20 := C (fun (x : ¬p273 s) => q1092 s x h19 a0 h1 a1 h4 h12 a2 h14 a4)
  let h21 := C (fun (x : ¬p1251 s) => q816 s x (q645 s (q101 s h7) h6) h20)
  let h22 := q204 s h21
  let h23 := C (fun (x : ¬p248 s) => q534 s (q231 s (C (q1078 s h6 h20 a2 a3 h11 h14 h2 h13 a0))) x (C (fun (x : ¬p250 s) => q800 s h16 x (C (q465 s h22)))))
  let h24 := q557 s (q243 s (C (fun (x : ¬p1142 s) => q847 s x h23)))
  let h25 := C (fun (x : ¬p1031 s) => q798 s x h4 (C (fun (x : ¬p214 s) => q460 s (q202 s h21) x a1)))
  let h26 := q466 s h22 (q801 s h16 (q865 s h17))
  let h27 := C (fun (x : ¬p211 s) => q722 s (q119 s (C (fun (x : ¬p1150 s) => q714 s x h26))) x a1)
  let h28 := q482 s (q46 s (C (fun (x : ¬p1010 s) => q366 s x h15 h27)))
  q610 s (q267 s (C (fun (x : ¬p1043 s) => q860 s x h24 h10))) (q400 s (q178 s h25) h28) h0
private theorem q1094 (s : Local) : p211 s → ¬p212 s → p429 s → p1023 s → ¬p16 s → ¬p256 s → p225 s → p1221 s → ¬p247 s → ¬p239 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
  let h0 := C (q507 s (q132 s (C (fun (x : ¬p1090 s) => q755 s x a9 a0))))
  let h1 := C (fun (x : ¬p353 s) => q627 s x a4 (C (q514 s (fun (x : p332 s) => q64 s x a3))))
  let h2 := q593 s (q84 s (C (fun (x : ¬p1120 s) => q537 s x a8 h0))) a1
  let h3 := q851 s (fun (x : p1152 s) => q250 s x (C (fun (x : ¬p1025 s) => q570 s x h2 a6))) a5
  let h4 := C (fun (x : ¬p1126 s) => q584 s x h3)
  let h5 := C (fun (x : ¬p356 s) => q453 s x a4 (C (q580 s (fun (x : p362 s) => q81 s x h4))))
  let h6 := fun (x : p932 s) => q220 s x (C (fun (x : ¬p823 s) => q1070 s x h2 (q153 s a7) (q100 s h1)))
  q1032 s h3 (C (q632 s (q97 s h5))) (C (fun (x : ¬p923 s) => q985 s x h6)) (C (fun (x : ¬p1226 s) => q1012 s x (fun (x : p1262 s) => q259 s x h4))) a2 a7
private theorem q1095 (s : Local) : p185 s → p1221 s → p138 s → ¬p128 s → p1024 s → p429 s → ¬p218 s → ¬p98 s → p923 s → p1226 s → ¬p188 s → ¬p16 s → p49 s → ¬p277 s → ¬p256 s → p225 s → p1023 s → ¬p247 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =>
  let h0 := C (fun (x : ¬p901 s) => q482 s x a0)
  let h1 := q793 s (q207 s (C (fun (x : ¬p991 s) => q817 s x a0)))
  let h2 := fun (x : p211 s) => q1094 s x (q367 s (fun (x : p1010 s) => q46 s x h0)) a5 a16 a11 a14 a15 a1 a17 h1
  let h3 := q715 s (fun (x : p1150 s) => q119 s x (C (fun (x : ¬p1005 s) => q722 s x h2 a15))) a14
  let h4 := C (fun (x : ¬p1109 s) => q507 s x h3)
  let h5 := C (q757 s (fun (x : p1270 s) => q134 s x (C (fun (x : ¬p1107 s) => q758 s x h3))))
  let h6 := q544 s (fun (x : p1220 s) => q88 s x (C (fun (x : ¬p1102 s) => q600 s x h3))) a13
  let h7 := C (fun (x : ¬p1227 s) => q595 s x a13 h5)
  let h8 := C (fun (x : ¬p406 s) => q916 s x (q380 s (fun (x : p490 s) => q56 s x h4)) a12)
  let h9 := C (fun (x : ¬p357 s) => q461 s x a11 (C (q591 s (fun (x : p372 s) => q85 s x h7))))
  let h10 := fun (x : p908 s) => q312 s h8 h0 x (C (fun (x : ¬p1106 s) => q749 s x h3)) h4 (C (fun (x : ¬p1208 s) => q915 s x h6))
  let h11 := C (q493 s (q123 s (C (q983 s h10))))
  let h12 := C (fun (x : ¬p929 s) => q837 s x a10 (C (fun (x : ¬p208 s) => q743 s (fun (x : p990 s) => q128 s x h4) x (C (q485 s h10)))))
  let h13 := C (fun (x : ¬p1029 s) => q840 s x a6 (C (fun (x : ¬p238 s) => q754 s (fun (x : p1090 s) => q132 s x h4) x h11)))
  let h14 := C (fun (x : ¬p776 s) => q693 s x (q824 s (fun (x : p727 s) => q319 s x a4 h13 h7 a1 a5) a3) a2)
  q869 s (fun (x : p667 s) => q266 s x h14) (q920 s (fun (x : p626 s) => q316 s x a8 h12 a9 a1 a5) a7) (C (q638 s (q99 s h9)))
private theorem q1096 (s : Local) : p221 s → ¬p98 s → p138 s → ¬p128 s → p429 s → p1024 s → ¬p16 s → ¬p256 s → p225 s → ¬p1012 s → ¬p912 s → p49 s → p288 s → ¬p1212 s → ¬p1112 s → p192 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
  let h0 := C (q1008 s a13)
  let h1 := C (fun (x : ¬p1013 s) => q406 s x a0)
  let h2 := q358 s a10
  let h3 := C (fun (x : ¬p190 s) => q610 s (q267 s (C (fun (x : ¬p1043 s) => q861 s x a0))) x a15)
  let h4 := q369 s a14 (q802 s (fun (x : p1131 s) => q181 s x h1))
  let h5 := q378 s a13 (q805 s (fun (x : p1231 s) => q182 s x h1))
  let h6 := C (fun (x : ¬p923 s) => q526 s x h2 h3)
  let h7 := C (fun (x : ¬p1226 s) => q590 s x h5 a12)
  let h8 := C (fun (x : ¬p356 s) => q453 s x a6 (C (q580 s (fun (x : p362 s) => q83 s x h7))))
  let h9 := C (fun (x : ¬p246 s) => q1032 s x (C (q632 s (q97 s h8))) h6 h7 a4 h0)
  let h10 := C (fun (x : ¬p217 s) => q570 s (q250 s (C (fun (x : ¬p1152 s) => q851 s x a7 h9))) x a8)
  let h11 := C (fun (x : ¬p913 s) => q400 s x (fun (x : p185 s) => q1095 s x h0 a2 a3 a5 a4 (q363 s a9) a1 h6 h7 h2 a6 a11 h5 a7 a8 (C (fun (x : ¬p1023 s) => q530 s x a0)) h4) h3)
  q178 s (C (fun (x : ¬p1031 s) => q799 s x (C (fun (x : ¬p215 s) => q362 s a9 x h10)))) h11
private theorem q1097 (s : Local) : ¬p923 s → p54 s → ¬p16 s → p1251 s → p454 s → p1256 s → p1156 s → p1151 s → ¬p712 s → ¬p935 s → ¬p188 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
  let h0 := q630 s a9 (q526 s a0 a10)
  let h1 := C (q517 s (q215 s (C (q985 s a0))))
  let h2 := C (fun (x : ¬p751 s) => q933 s x (q674 s (fun (x : p765 s) => q289 s x a6)) (C (fun (x : ¬p124 s) => q351 s a8 x h1)))
  let h3 := C (q959 s (fun (x : p458 s) => q332 s (C (fun (x : ¬p958 s) => q935 s x h0)) a6 a7 x a4 h2))
  let h4 := q787 s (fun (x : p459 s) => q334 s (C (fun (x : ¬p959 s) => q937 s x h0)) a5 a3 x a4 h2) (q458 s (fun (x : p465 s) => q195 s x a6))
  let h5 := C (fun (x : ¬p389 s) => q508 s x (q468 s (fun (x : p358 s) => q43 s x h3) a2))
  q57 s h5 (C (fun (x : ¬p498 s) => q509 s x h4 a1))
private theorem q1098 (s : Local) : p225 s → ¬p16 s → ¬p468 s → ¬p1045 s → False := fun a0 a1 a2 a3 =>
  let h0 := C (fun (x : ¬p1156 s) => q1069 s x a1 a3 a2)
  let h1 := C (fun (x : ¬p223 s) => q676 s a3 x a0)
  let h2 := fun (x : p1265 s) => q306 s x h0
  let h3 := q288 s (C (q998 s a3))
  let h4 := fun (x : p665 s) => q276 s x h0
  let h5 := C (q669 s h3)
  let h6 := C (q903 s h2)
  let h7 := q906 s h2
  let h8 := C (fun (x : ¬p1225 s) => q1093 s x a0 h0 h3 a1 a2 h1)
  let h9 := q564 s (fun (x : p352 s) => q78 s x h8) a1
  let h10 := fun (x : p256 s) => q1076 s x h5 a1 h7 a0 a2 h1
  let h11 := C (fun (x : ¬p321 s) => q342 s x h9)
  let h12 := q14 s h11
  let h13 := q9 s h11
  let h14 := q11 s h11
  let h15 := q12 s h11
  let h16 := q8 s h11
  let h17 := C (q373 s (q13 s (C (fun (x : ¬p328 s) => q372 s x h9))))
  let h18 := C (fun (x : ¬p49 s) => q456 s (fun (x : p465 s) => q195 s x h0) x (C (q356 s (fun (x : p452 s) => q158 s x h8))))
  let h19 := C (fun (x : ¬p429 s) => q950 s x (q16 s (C (fun (x : ¬p329 s) => q382 s x h9))))
  let h20 := C (fun (x : ¬p1024 s) => q556 s x (q363 s h14) h1)
  let h21 := C (fun (x : ¬p1023 s) => q1054 s h9 h5 a1 h7 a0 x a2)
  let h22 := fun (x : p445 s) => q146 s x (C (fun (x : ¬p554 s) => q1071 s x a1 h4 (fun (x : p1242 s) => q244 s x h20)))
  let h23 := C (fun (x : ¬p353 s) => q627 s x a1 (C (q514 s (fun (x : p332 s) => q64 s x h21))))
  let h24 := fun (x : p221 s) => q1096 s x (q344 s (q5 s h11)) (C (q672 s (fun (x : p765 s) => q289 s x h0))) (q352 s h16) h19 h20 a1 h10 a0 h14 h13 h18 h6 h12 h15 h5
  let h25 := q868 s (fun (x : p1243 s) => q272 s x (C (fun (x : ¬p1034 s) => q614 s x h24 h1)))
  let h26 := C (fun (x : ¬p1226 s) => q590 s x (q829 s (fun (x : p1232 s) => q230 s x h21) h25) h6)
  let h27 := C (fun (x : ¬p1251 s) => q816 s x (q645 s (q101 s h23) h25) (C (q376 s h12)))
  let h28 := C (fun (x : ¬p923 s) => q1097 s x h17 a1 h27 (C (q955 s h22)) (C (fun (x : ¬p1256 s) => q1016 s x h2)) h0 (C (fun (x : ¬p1151 s) => q812 s x h10 (C (q368 s h15)))) h16 (q96 s h23) (q358 s h13))
  let h29 := C (fun (x : ¬p1025 s) => q570 s x (q825 s (fun (x : p1032 s) => q225 s x h28) h24) a0)
  q1032 s (q851 s (fun (x : p1152 s) => q250 s x h29) h10) (C (q632 s h4)) h28 h26 h19 (C (q1008 s h12))
private theorem q1099 (s : Local) : p105 s → ¬p16 s → ¬p1242 s → ¬p665 s → False := q1098 (mirror (rotate s 1))
private theorem q1100 (s : Local) : p204 s → ¬p115 s → ¬p575 s → ¬p998 s → False := q1098 (mirror (rotate s 4))
private theorem q1101 (s : Local) : p72 s → ¬p283 s → ¬p1131 s → ¬p554 s → False := q1098 (mirror (rotate s 0))
private theorem q1102 (s : Local) : p1034 s → ¬p284 s → ¬p16 s → p256 s → False := fun a0 a1 a2 a3 =>
  let h0 := C (fun (x : ¬p354 s) => q668 s x a2 (C (q601 s (fun (x : p343 s) => q92 s x a0))))
  let h1 := C (fun (x : ¬p1135 s) => q642 s x (q865 s (fun (x : p1143 s) => q271 s x a0)) a3)
  let h2 := q627 s (fun (x : p353 s) => q100 s x h1) a2
  let h3 := C (q539 s (q66 s (C (fun (x : ¬p332 s) => q514 s x h2))))
  let h4 := C (fun (x : ¬p1252 s) => q854 s x (q688 s (q115 s h0) a1) h3)
  let h5 := C (fun (x : ¬p1124 s) => q559 s x (C (fun (x : ¬p254 s) => q682 s (q113 s h0) x a3)))
  let h6 := C (q418 s (q27 s (C (fun (x : ¬p331 s) => q385 s x h2))))
  let h7 := C (fun (x : ¬p1221 s) => q773 s x (q848 s (fun (x : p1242 s) => q246 s x h5) a1) h6)
  q573 s (q253 s h4) (q370 s (q168 s h7)) a3
private theorem q1103 (s : Local) : ¬p1023 s → p256 s → ¬p281 s → ¬p278 s → p220 s → ¬p16 s → p190 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (fun (x : ¬p1012 s) => q363 s x (C (fun (x : ¬p218 s) => q529 s a0 x a4)))
  let h1 := C (fun (x : ¬p1115 s) => q467 s x (q769 s (fun (x : p1121 s) => q165 s x h0)) a1)
  let h2 := C (fun (x : ¬p352 s) => q564 s x a5 (C (q342 s (fun (x : p321 s) => q11 s x h0))))
  let h3 := q78 s h2
  let h4 := C (fun (x : ¬p1253 s) => q879 s x (q577 s h3 a3) (C (fun (x : ¬p279 s) => q1053 s x a4 (C (q2 s a6)))))
  let h5 := C (fun (x : ¬p1123 s) => q535 s x (C (fun (x : ¬p251 s) => q642 s (q282 s h4) x a1)))
  let h6 := C (fun (x : ¬p277 s) => q576 s h3 x (C (q815 s (fun (x : p1251 s) => q204 s x h1))))
  q829 s (fun (x : p1232 s) => q231 s x h5) a2 h6
private theorem q1104 (s : Local) : p256 s → ¬p16 s → p192 s → p222 s → ¬p1165 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (fun (x : ¬p260 s) => q899 s a4 x a0)
  let h1 := q857 s (fun (x : p1262 s) => q259 s x (C (fun (x : ¬p1126 s) => q586 s x h0)))
  let h2 := q883 s (fun (x : p1263 s) => q285 s x (C (fun (x : ¬p1136 s) => q655 s x h0)))
  let h3 := q894 s (fun (x : p1264 s) => q300 s x (C (fun (x : ¬p1146 s) => q697 s x h0)))
  let h4 := fun (x : p1034 s) => q1102 s x h3 a1 a0
  let h5 := C (fun (x : ¬p190 s) => q610 s (q267 s (C (q996 s h4))) x a2)
  let h6 := C (fun (x : ¬p1023 s) => q1103 s x a0 h2 h1 (C (fun (x : ¬p220 s) => q613 s h4 x a3)) a1 h5)
  let h7 := C (fun (x : ¬p353 s) => q627 s x a1 (C (q514 s (fun (x : p332 s) => q64 s x h6))))
  let h8 := C (fun (x : ¬p1125 s) => q573 s x (q828 s (fun (x : p1132 s) => q229 s x h6)) a0)
  let h9 := q101 s h7
  let h10 := fun (x : p1252 s) => q253 s x h8
  let h11 := C (fun (x : ¬p1243 s) => q867 s x h3 (C (fun (x : ¬p280 s) => q644 s h9 x (C (q853 s h10)))))
  let h12 := C (fun (x : ¬p1224 s) => q560 s x (q854 s h10 (q645 s h9 h2)))
  let h13 := C (fun (x : ¬p1145 s) => q682 s x (q618 s (q273 s h11)) a0)
  let h14 := C (fun (x : ¬p354 s) => q668 s x a1 (C (q545 s (fun (x : p342 s) => q72 s x h12))))
  q113 s h14 h13
private theorem q1105 (s : Local) : p76 s → ¬p16 s → p138 s → p108 s → ¬p545 s → False := q1104 (mirror (rotate s 1))
private theorem q1106 (s : Local) : ¬p9 s → p123 s → p1034 s → ¬p16 s → ¬p56 s → p218 s → ¬p945 s → p1156 s → p1151 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
  let h0 := C (fun (x : ¬p331 s) => q385 s x a0)
  let h1 := C (fun (x : ¬p335 s) => q394 s x a0)
  let h2 := C (q423 s (q28 s (C (fun (x : ¬p339 s) => q422 s x a0))))
  let h3 := C (q416 s (q26 s (C (fun (x : ¬p338 s) => q414 s x a0))))
  q1086 s a5 (q22 s h0) a3 a2 (q27 s h0) a4 (C (fun (x : ¬p332 s) => q514 s x a0)) a6 a7 a8 a1 (C (q523 s (q62 s h1))) h2 h3 (q20 s h1)
private theorem q1107 (s : Local) : p1024 s → p273 s → p6 s → ¬p343 s → p258 s → p249 s → ¬p1123 s → ¬p1121 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  let h0 := q847 s (fun (x : p1142 s) => q243 s x a0)
  let h1 := fun (x : p1263 s) => q285 s x (C (fun (x : ¬p1136 s) => q653 s x (q534 s a6 h0) a4))
  let h2 := fun (x : p1231 s) => q183 s x (C (fun (x : ¬p1113 s) => q410 s x (q768 s a7 h0) a5))
  let h3 := C (fun (x : ¬p280 s) => q803 s h2 x a1)
  let h4 := fun (x : p364 s) => q117 s x (C (fun (x : ¬p1246 s) => q702 s x (C (fun (x : ¬p290 s) => q882 s h1 x h3))))
  let h5 := C (fun (x : ¬p1223 s) => q541 s x (q849 s (fun (x : p1242 s) => q244 s x a0)) h3)
  let h6 := C (fun (x : ¬p14 s) => q602 s a3 x (C (fun (x : ¬p10 s) => q515 s (fun (x : p332 s) => q66 s x h5) x a2)))
  q692 s h4 h6
private theorem q1108 (s : Local) : ¬p255 s → ¬p16 s → p1058 s → p1056 s → p957 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (fun (x : ¬p1157 s) => q720 s x a0)
  let h1 := q468 s (q326 s a4 a3 a2 h0 (C (fun (x : ¬p1150 s) => q714 s x a0))) a1
  let h2 := q862 s (q327 s a4 a3 a2 h0 (C (fun (x : ¬p1153 s) => q876 s x a0))) (q634 s (fun (x : p665 s) => q274 s x a3))
  q1100 s (C (q895 s (fun (x : p985 s) => q302 s x a2))) h2 (fun (x : p575 s) => q249 s x h0) (q129 s (C (fun (x : ¬p389 s) => q508 s x h1)))
private theorem q1109 (s : Local) : ¬p54 s → ¬p115 s → p381 s → p389 s → p1280 s → False := q1108 (rotate s 3)
private theorem q1110 (s : Local) : ¬p9 s → ¬p250 s → p430 s → p432 s → p531 s → False := q1108 (mirror (rotate s 9))
private theorem q1111 (s : Local) : ¬p190 s → ¬p1135 s → ¬p16 s → ¬p286 s → p1058 s → p1056 s → p1034 s → p218 s → p1156 s → ¬p256 s → p1050 s → ¬p935 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
  let h0 := fun (x : p665 s) => q274 s x a5
  let h1 := C (fun (x : ¬p957 s) => q929 s x (q630 s a11 a0))
  let h2 := C (q536 s (fun (x : p1120 s) => q84 s x (C (fun (x : ¬p1002 s) => q594 s x a7))))
  let h3 := C (fun (x : ¬p354 s) => q668 s x a2 (C (q601 s (fun (x : p343 s) => q92 s x a6))))
  let h4 := C (fun (x : ¬p254 s) => q864 s (fun (x : p1143 s) => q271 s x a6) x (C (fun (x : ¬p250 s) => q641 s a1 x (C (fun (x : ¬p255 s) => q1108 s x a2 a4 a5 h1)))))
  let h5 := fun (x : p1242 s) => q246 s x (C (fun (x : ¬p1124 s) => q559 s x h4))
  let h6 := fun (x : p105 s) => q1099 s x a2 h5 h0
  let h7 := C (q977 s (q90 s (C (fun (x : ¬p650 s) => q606 s x h6))))
  let h8 := C (q980 s (q213 s (C (fun (x : ¬p652 s) => q821 s x h6))))
  let h9 := q120 s (C (q947 s (fun (x : p357 s) => q328 s h1 a5 a10 x h3 h7)))
  let h10 := fun (x : p387 s) => q131 s x (C (fun (x : ¬p1278 s) => q752 s x (q724 s h9 a3)))
  let h11 := q1021 s (C (fun (x : ¬p358 s) => q468 s x a2 (C (q751 s h10))))
  q333 s (C (fun (x : ¬p958 s) => q988 s x (fun (x : p985 s) => q302 s x a4))) a8 (C (fun (x : ¬p1152 s) => q851 s x a9 h2)) (C (fun (x : ¬p558 s) => q969 s x h11)) (C (fun (x : ¬p554 s) => q1071 s x a2 h0 h5)) h8
private theorem q1112 (s : Local) : ¬p273 s → p353 s → p958 s → p1156 s → p354 s → ¬p16 s → ¬p256 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (fun (x : ¬p1210 s) => q384 s x a0)
  let h1 := C (q505 s (fun (x : p381 s) => q55 s x (C (fun (x : ¬p1218 s) => q506 s x a0))))
  let h2 := C (fun (x : ¬p358 s) => q468 s x a5 h1)
  let h3 := C (fun (x : ¬p1150 s) => q715 s x a6 (C (q512 s (q58 s h0))))
  let h4 := fun (x : p550 s) => q67 s x (C (fun (x : ¬p705 s) => q977 s x (q331 s a2 a3 h3 h2 a4)))
  let h5 := C (fun (x : ¬p109 s) => q633 s (fun (x : p665 s) => q276 s x a3) x (C (q606 s (q330 s a2 a3 h3 h2 a1))))
  let h6 := C (fun (x : ¬p76 s) => q522 s h4 x (C (q348 s (q17 s h0))))
  q1073 s (q43 s h2) h6 a5 h5 (fun (x : p565 s) => q248 s x a3)
private theorem q1113 (s : Local) : p250 s → ¬p1223 s → p273 s → ¬p245 s → ¬p1143 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := fun (x : p1242 s) => q246 s x (C (fun (x : ¬p1124 s) => q559 s x (C (fun (x : ¬p254 s) => q864 s a4 x a0))))
  let h1 := C (fun (x : ¬p280 s) => q803 s (fun (x : p1231 s) => q183 s x (C (fun (x : ¬p1113 s) => q411 s x a3 a0))) x a2)
  q541 s a1 (q849 s h0) h1
private theorem q1114 (s : Local) : p16 s → ¬p445 s → p39 s → ¬p11 s → ¬p365 s → False := q1113 (rotate s 2)
private theorem q1115 (s : Local) : p250 s → ¬p1043 s → p225 s → ¬p257 s → ¬p1123 s → False := q1113 (mirror (rotate s 7))
private theorem q1116 (s : Local) : ¬p250 s → p190 s → p157 s → ¬p215 s → ¬p1135 s → p243 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := fun (x : p1095 s) => q307 s x (C (fun (x : ¬p1159 s) => q907 s x (q641 s a4 a0)))
  q908 s h0 (fun (x : p237 s) => q1075 s (C (fun (x : ¬p1131 s) => q800 s x a0 a5)) a1 a2 x a3)
private theorem q1117 (s : Local) : p353 s → p223 s → ¬p16 s → p1059 s → p1056 s → p1058 s → ¬p945 s → p1156 s → ¬p256 s → ¬p823 s → ¬p923 s → p1034 s → p218 s → p1050 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
  let h0 := q100 s a0
  let h1 := fun (x : p665 s) => q276 s x a7
  let h2 := C (fun (x : ¬p958 s) => q988 s x (fun (x : p985 s) => q302 s x a5))
  let h3 := C (q842 s (q261 s (C (fun (x : ¬p1092 s) => q1000 s x a12))))
  let h4 := q553 s (q238 s (C (fun (x : ¬p1042 s) => q845 s x a12)))
  let h5 := C (q342 s (fun (x : p321 s) => q11 s x (C (fun (x : ¬p1012 s) => q363 s x a12))))
  let h6 := C (fun (x : ¬p354 s) => q668 s x a2 (C (fun (x : ¬p12 s) => q1067 s x a1 (C (q669 s a6)))))
  let h7 := q645 s (q101 s a0) (q868 s (fun (x : p1243 s) => q272 s x a11))
  let h8 := C (q1010 s (q78 s (C (fun (x : ¬p352 s) => q564 s x a2 h5))))
  let h9 := C (fun (x : ¬p190 s) => q1111 s x h0 a2 h7 a5 a4 a11 a12 a7 a8 a13 (q96 s a0))
  let h10 := fun (x : p1021 s) => q160 s x (C (fun (x : ¬p912 s) => q358 s x (C (fun (x : ¬p188 s) => q526 s a10 x h9))))
  let h11 := q204 s (C (fun (x : ¬p1251 s) => q816 s x h7 (C (fun (x : ¬p273 s) => q1112 s x a0 h2 a7 h6 a2 a8))))
  let h12 := C (q604 s (q262 s (C (fun (x : ¬p943 s) => q858 s x h4 h9))))
  let h13 := C (fun (x : ¬p254 s) => q864 s (fun (x : p1143 s) => q271 s x a11) x (C (fun (x : ¬p250 s) => q1116 s x h9 (C (fun (x : ¬p157 s) => q521 s a9 x h12)) (q766 s h10) h0 (C (q465 s h11)))))
  let h14 := fun (x : p1242 s) => q246 s x (C (fun (x : ¬p1124 s) => q559 s x h13))
  let h15 := C (fun (x : ¬p554 s) => q1071 s x a2 h1 h14)
  let h16 := fun (x : p105 s) => q1099 s x a2 h14 h1
  let h17 := C (q980 s (q213 s (C (fun (x : ¬p652 s) => q821 s x h16))))
  let h18 := fun (x : p76 s) => q1105 s x a2 (C (q672 s (fun (x : p765 s) => q289 s x a7))) (C (q632 s h1)) (fun (x : p545 s) => q214 s x (C (fun (x : ¬p654 s) => q607 s x h16)))
  let h19 := C (q969 s (fun (x : p558 s) => q333 s h2 a7 (C (fun (x : ¬p1152 s) => q851 s x a8 h3)) x h15 h17))
  let h20 := fun (x : p559 s) => q335 s (C (fun (x : ¬p959 s) => q989 s x (fun (x : p995 s) => q304 s x a3))) (C (fun (x : ¬p1256 s) => q1016 s x (fun (x : p1265 s) => q306 s x a7))) h8 x h15 h17
  let h21 := C (fun (x : ¬p389 s) => q508 s x (q468 s (fun (x : p358 s) => q1021 s x h19) a2))
  q834 s h20 h18 (C (q974 s (q87 s h21)))
private theorem q1118 (s : Local) : p223 s → p218 s → ¬p16 s → ¬p56 s → ¬p256 s → ¬p945 s → p1156 s → p1059 s → p1056 s → p1058 s → ¬p823 s → ¬p923 s → p1050 s → ¬p221 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
  let h0 := C (fun (x : ¬p1034 s) => q614 s x a13 a0)
  let h1 := q627 s (fun (x : p353 s) => q1117 s x a0 a2 a7 a8 a9 a5 a6 a4 a10 a11 h0 a1 a12) a2
  let h2 := C (fun (x : ¬p331 s) => q385 s x h1)
  let h3 := q1106 s h1 (C (q387 s (q18 s h2))) h0 a2 a3 a1 a5 a6
  q812 s h3 a4 (C (q409 s (q24 s h2)))
private theorem q1119 (s : Local) : ¬p273 s → p958 s → p1156 s → ¬p16 s → ¬p256 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (q385 s (fun (x : p331 s) => q27 s x (C (fun (x : ¬p1213 s) => q418 s x a0))))
  let h1 := C (q425 s (fun (x : p341 s) => q36 s x (C (fun (x : ¬p1214 s) => q445 s x a0))))
  q1112 s a0 (C (fun (x : ¬p353 s) => q627 s x a3 h0)) a1 a2 (C (fun (x : ¬p354 s) => q668 s x a3 h1)) a3 a4
private theorem q1120 (s : Local) : ¬p6 s → p1069 s → p1267 s → ¬p49 s → ¬p289 s → False := q1119 (rotate s 1)
private theorem q1121 (s : Local) : ¬p354 s → ¬p1131 s → p949 s → p288 s → p273 s → ¬p16 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := q668 s a0 a5
  let h1 := C (fun (x : ¬p345 s) => q946 s x a0)
  let h2 := fun (x : p283 s) => q1041 s (C (fun (x : ¬p341 s) => q425 s x h0)) x a1
  let h3 := C (fun (x : ¬p449 s) => q957 s x (q37 s (C (fun (x : ¬p349 s) => q446 s x h0))))
  let h4 := C (fun (x : ¬p541 s) => q759 s x (fun (x : p72 s) => q1101 s x h2 a1 (q68 s h1)))
  q325 s a2 (C (fun (x : ¬p1246 s) => q700 s x h2 a3)) (C (fun (x : ¬p1241 s) => q808 s x h2 a4)) h3 (C (fun (x : ¬p443 s) => q1065 s h1 x h2 a1)) (C (q975 s (q136 s h4)))
private theorem q1122 (s : Local) : p332 s → ¬p1131 s → p1056 s → p957 s → ¬p16 s → p1058 s → p273 s → ¬p1235 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  let h0 := q801 s a1 (q535 s (q65 s a0))
  let h1 := q645 s a7 (q542 s (q66 s a0))
  q204 s (C (fun (x : ¬p1251 s) => q816 s x h1 a6)) (C (fun (x : ¬p1115 s) => q466 s x h0 (C (fun (x : ¬p255 s) => q1108 s x a4 a5 a2 a3))))
private theorem q1123 (s : Local) : p286 s → ¬p1245 s → ¬p1235 s → p258 s → ¬p1225 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := q300 s (C (fun (x : ¬p1264 s) => q894 s x (C (fun (x : ¬p284 s) => q688 s a1 x a0))))
  let h1 := q273 s (C (fun (x : ¬p1243 s) => q868 s x (C (fun (x : ¬p281 s) => q645 s a2 x a0))))
  let h2 := q231 s (C (fun (x : ¬p1232 s) => q830 s x (C (fun (x : ¬p278 s) => q577 s a4 x a0))))
  q695 s h0 (q617 s h1 (q535 s h2)) a3
private theorem q1124 (s : Local) : ¬p255 s → p1056 s → p957 s → ¬p16 s → p1058 s → False := fun a0 a1 a2 a3 a4 =>
  q1108 s a0 a3 a4 a1 a2
private theorem q1125 (s : Local) : ¬p1131 s → p957 s → p1156 s → p958 s → ¬p16 s → p1056 s → p1051 s → p126 s → p190 s → ¬p221 s → p222 s → p6 s → ¬p945 s → p217 s → p1058 s → ¬p1235 s → p949 s → ¬p215 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =>
  let h0 := C (fun (x : ¬p255 s) => q1108 s x a4 a14 a5 a1)
  let h1 := fun (x : p1165 s) => q303 s x a5
  let h2 := C (fun (x : ¬p273 s) => q1119 s x a3 a2 a4 (fun (x : p256 s) => q1104 s x a4 (C (q669 s a12)) a10 h1))
  let h3 := C (fun (x : ¬p277 s) => q773 s (fun (x : p1221 s) => q166 s x (C (fun (x : ¬p1012 s) => q362 s x a17 a13))) x h2)
  let h4 := C (fun (x : ¬p354 s) => q1121 s x a0 a16 (C (q903 s (fun (x : p1265 s) => q306 s x a2))) h2 a4)
  let h5 := q7 s (C (fun (x : ¬p323 s) => q944 s x (fun (x : p332 s) => q1122 s x a0 a5 a1 a4 a14 h2 a15)))
  let h6 := C (fun (x : ¬p1114 s) => q442 s x (q802 s a0) (C (fun (x : ¬p253 s) => q681 s (q113 s h4) x h0)))
  let h7 := fun (x : p286 s) => q1123 s x (q115 s h4) a15 (C (q1007 s a2 h0)) (q78 s (C (fun (x : ¬p352 s) => q564 s x a4 a11)))
  let h8 := C (fun (x : ¬p283 s) => q808 s (fun (x : p1241 s) => q192 s x h6) x h2)
  let h9 := q204 s (C (fun (x : ¬p1251 s) => q816 s x h7 h2))
  let h10 := C (fun (x : ¬p244 s) => q466 s h9 x h0)
  let h11 := fun (x : p1232 s) => q231 s x (C (fun (x : ¬p1123 s) => q535 s x (C (fun (x : ¬p251 s) => q801 s a0 x h10))))
  let h12 := q273 s (C (fun (x : ¬p1243 s) => q868 s x (C (fun (x : ¬p281 s) => q829 s h11 x h3))))
  let h13 := q618 s h12
  let h14 := fun (x : p1264 s) => q300 s x (C (fun (x : ¬p1146 s) => q696 s x h13 (C (fun (x : ¬p259 s) => q898 s h1 x h0))))
  let h15 := fun (x : p342 s) => q72 s x (C (fun (x : ¬p1224 s) => q562 s x (q830 s h11) h8))
  let h16 := C (fun (x : ¬p214 s) => q438 s (q191 s (C (fun (x : ¬p1141 s) => q807 s x h13 h10))) x a10)
  let h17 := fun (x : p363 s) => q104 s x (C (fun (x : ¬p1236 s) => q657 s x (C (fun (x : ¬p290 s) => q893 s h14 x h8))))
  let h18 := C (fun (x : ¬p185 s) => q400 s (q178 s (C (fun (x : ¬p1031 s) => q798 s x a9 h16))) x a8)
  let h19 := C (fun (x : ¬p124 s) => q351 s (q148 s (C (fun (x : ¬p921 s) => q763 s x h18))) x a7)
  let h20 := C (fun (x : ¬p751 s) => q933 s x (q674 s (fun (x : p765 s) => q289 s x a2)) h19)
  let h21 := q19 s (C (fun (x : ¬p334 s) => q389 s x (q649 s h17) (C (fun (x : ¬p13 s) => q546 s h15 x a11))))
  let h22 := C (fun (x : ¬p454 s) => q429 s x (q458 s (fun (x : p465 s) => q195 s x a2)) (C (fun (x : ¬p43 s) => q392 s h21 x (C (q347 s h5)))))
  let h23 := q201 s (C (q958 s (fun (x : p457 s) => q329 s a1 a5 a6 x h22 h20)))
  let h24 := fun (x : p387 s) => q131 s x (C (fun (x : ¬p1278 s) => q752 s x (q724 s h23 h7)))
  let h25 := q43 s (C (fun (x : ¬p358 s) => q468 s x a4 (C (q751 s h24))))
  q959 s (fun (x : p458 s) => q332 s a3 a2 (C (q1003 s h9)) x h22 h20) h25
private theorem q1126 (s : Local) : p1043 s → p1056 s → ¬p16 s → p1058 s → p1059 s → ¬p1235 s → p222 s → ¬p923 s → ¬p823 s → p1156 s → p1051 s → p126 s → ¬p221 s → ¬p945 s → p217 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
  let h0 := q267 s a0
  let h1 := C (q669 s a13)
  let h2 := C (fun (x : ¬p157 s) => q521 s a8 x (C (q604 s (q264 s a0))))
  let h3 := C (fun (x : ¬p190 s) => q610 s h0 x h1)
  let h4 := q611 s h0 (q527 s a7)
  let h5 := C (fun (x : ¬p912 s) => q358 s x (C (fun (x : ¬p188 s) => q526 s a7 x h3)))
  let h6 := C (fun (x : ¬p949 s) => q889 s x h4 (C (q900 s (fun (x : p995 s) => q304 s x a4))))
  let h7 := q766 s (fun (x : p1021 s) => q160 s x h5)
  let h8 := C (fun (x : ¬p1131 s) => q1125 s x (C (fun (x : ¬p957 s) => q929 s x (q670 s a13 h4))) a9 (C (fun (x : ¬p958 s) => q988 s x (fun (x : p985 s) => q302 s x a3))) a2 a1 a10 a11 h3 a12 a6 (C (q342 s (fun (x : p321 s) => q9 s x h5))) a13 a14 a3 a5 h6 h7)
  let h9 := C (fun (x : ¬p921 s) => q763 s x (C (fun (x : ¬p185 s) => q400 s (q179 s h8) x h3)))
  let h10 := C (fun (x : ¬p801 s) => q459 s x (C (fun (x : ¬p155 s) => q355 s (q155 s h9) x h2)))
  let h11 := q132 s (C (fun (x : ¬p1090 s) => q753 s x (fun (x : p237 s) => q1075 s h8 h3 h2 x h7)))
  let h12 := C (fun (x : ¬p903 s) => q652 s x (q361 s (fun (x : p910 s) => q40 s x h10)) h3)
  let h13 := C (fun (x : ¬p1150 s) => q715 s x (fun (x : p256 s) => q1104 s x a2 h1 a6 (fun (x : p1165 s) => q303 s x a1)) (C (q507 s h11)))
  q616 s (fun (x : p1030 s) => q103 s x h12) (q405 s (q181 s h8) h7) (C (q721 s (q119 s h13)))
private theorem q1127 (s : Local) : p255 s → p1256 s → ¬p923 s → ¬p16 s → p1156 s → p1251 s → ¬p935 s → ¬p443 s → ¬p945 s → p217 s → p273 s → ¬p56 s → p282 s → ¬p281 s → ¬p248 s → ¬p1135 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
  let h0 := q204 s a5
  let h1 := C (fun (x : ¬p1123 s) => q534 s x a14 (C (fun (x : ¬p250 s) => q641 s a15 x a0)))
  let h2 := C (fun (x : ¬p1121 s) => q768 s x a14 (C (fun (x : ¬p244 s) => q466 s h0 x a0)))
  let h3 := fun (x : p352 s) => q78 s x (C (fun (x : ¬p1225 s) => q1078 s a13 a10 a4 a8 a9 a6 a11 a12 x (fun (x : p1232 s) => q231 s x h1)))
  let h4 := C (fun (x : ¬p43 s) => q392 s a7 x (C (q347 s (fun (x : p432 s) => q143 s x h1))))
  let h5 := q13 s (C (fun (x : ¬p328 s) => q372 s x (q564 s h3 a3)))
  let h6 := C (fun (x : ¬p454 s) => q429 s x (q458 s (fun (x : p465 s) => q197 s x a1)) h4)
  q1097 s a2 (C (q373 s h5)) a3 a5 h6 a1 a4 (C (q1003 s h0)) (q151 s h2) a6 (q358 s (q162 s h2))
private theorem q1128 (s : Local) : p6 s → p249 s → ¬p923 s → ¬p343 s → p1024 s → ¬p935 s → ¬p945 s → p217 s → ¬p56 s → ¬p16 s → p282 s → ¬p281 s → p1056 s → p1058 s → ¬p255 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
  let h0 := C (fun (x : ¬p1156 s) => q711 s x a14)
  let h1 := C (fun (x : ¬p190 s) => q630 s a5 x (C (q929 s (q1108 s a14 a9 a13 a12))))
  let h2 := C (fun (x : ¬p273 s) => q1119 s x (C (fun (x : ¬p958 s) => q988 s x (fun (x : p985 s) => q302 s x a13))) h0 a9 (fun (x : p256 s) => q3 s x a14))
  let h3 := fun (x : p1121 s) => q162 s x (C (fun (x : ¬p912 s) => q358 s x (C (fun (x : ¬p188 s) => q526 s a2 x h1))))
  let h4 := C (q1078 s a11 h2 h0 a6 a7 a5 a8 a10 (q78 s (C (fun (x : ¬p352 s) => q564 s x a9 a0))))
  q1107 s a4 h2 a0 a3 (C (q897 s (fun (x : p1165 s) => q303 s x a12))) a1 (q231 s h4) h3
private theorem q1129 (s : Local) : p353 s → ¬p1023 s → p1156 s → ¬p945 s → ¬p56 s → p1059 s → p1056 s → p1058 s → p1050 s → p222 s → p1051 s → ¬p16 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
  let h0 := C (q994 s a1)
  let h1 := q101 s a0
  let h2 := q530 s a1
  let h3 := q96 s a0
  let h4 := q100 s a0
  let h5 := C (q635 s (q98 s a0))
  let h6 := q222 s h0
  let h7 := q225 s h0
  let h8 := fun (x : p256 s) => q1104 s x a11 (C (q669 s a3)) a9 (fun (x : p1165 s) => q303 s x a6)
  let h9 := C (fun (x : ¬p217 s) => q528 s a1 x h5)
  let h10 := C (fun (x : ¬p273 s) => q1119 s x (C (fun (x : ¬p958 s) => q988 s x (fun (x : p985 s) => q302 s x a7))) a2 a11 h8)
  let h11 := fun (x : p1043 s) => q1126 s x a6 a11 a7 a5 h1 a9 h7 h6 a2 a10 (C (q517 s (q217 s h0))) h2 a3 h9
  let h12 := C (fun (x : ¬p1034 s) => q996 s x h11)
  let h13 := fun (x : p1243 s) => q272 s x h12
  let h14 := C (fun (x : ¬p223 s) => q859 s h11 x h5)
  let h15 := C (q866 s h13)
  let h16 := q868 s h13
  let h17 := C (fun (x : ¬p1024 s) => q556 s x (fun (x : p218 s) => q1118 s h14 x a11 a4 h8 a3 a2 a5 a6 a7 h6 h7 a8 h2) h14)
  let h18 := fun (x : p255 s) => q1127 s x (C (fun (x : ¬p1256 s) => q1016 s x (fun (x : p1265 s) => q306 s x a2))) h7 a11 a2 (C (fun (x : ¬p1251 s) => q816 s x (q645 s h1 h16) h10)) h3 (fun (x : p443 s) => q171 s x h12) a3 h9 h10 a4 h15 h16 (q847 s (fun (x : p1142 s) => q243 s x h17)) h4
  let h19 := C (fun (x : ¬p190 s) => q630 s h3 x (C (q929 s (q1108 s h18 a11 a7 a6))))
  let h20 := fun (x : p321 s) => q9 s x (C (fun (x : ¬p912 s) => q358 s x (C (fun (x : ¬p188 s) => q526 s h7 x h19))))
  q1128 s (C (q342 s h20)) (C (q640 s h4)) h7 (fun (x : p343 s) => q92 s x h12) h17 h3 a3 h9 a4 a11 h15 h16 a6 a7 h18
private theorem q1130 (s : Local) : p279 s → p219 s → ¬p16 s → p57 s → ¬p56 s → p332 s → ¬p945 s → p1156 s → p1151 s → p75 s → p54 s → ¬p453 s → p237 s → p222 s → ¬p286 s → p331 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
  let h0 := q66 s a5
  let h1 := q27 s a15
  let h2 := q22 s a15
  let h3 := q64 s a5
  let h4 := C (q669 s a6)
  let h5 := q399 s a11 (q458 s (fun (x : p465 s) => q195 s x a7))
  let h6 := fun (x : p220 s) => q1088 s a15 a0 h4 x h3
  let h7 := C (q640 s (q282 s (C (fun (x : ¬p1253 s) => q879 s x a14 a0))))
  let h8 := C (fun (x : ¬p939 s) => q987 s x (fun (x : p993 s) => q284 s x (C (fun (x : ¬p1039 s) => q873 s x h6 a12))))
  let h9 := fun (x : p218 s) => q1086 s x h2 a2 (C (fun (x : ¬p1034 s) => q613 s x h6 a13)) h1 a4 a5 a6 a7 a8 (C (q387 s (q18 s a15))) a9 a3 a10 a11
  let h10 := C (fun (x : ¬p1236 s) => q656 s x (q1043 s h1 a1 h7 h4 (C (fun (x : ¬p277 s) => q540 s h0 x a0))) (C (q903 s (fun (x : p1265 s) => q306 s x a7))))
  let h11 := q150 s (C (fun (x : ¬p1021 s) => q765 s x h9 (C (fun (x : ¬p214 s) => q404 s h2 x a1))))
  let h12 := C (fun (x : ¬p736 s) => q924 s x (q518 s (q59 s a5) (q352 s h11)) (C (q672 s (fun (x : p765 s) => q289 s x a7))))
  q320 s h12 (C (fun (x : ¬p934 s) => q1042 s (C (fun (x : ¬p274 s) => q419 s h1 x a0)) h4 (q63 s a5) h3 (q61 s a5) x (q542 s h0))) h8 h10 (C (q1009 s h1)) (C (fun (x : ¬p439 s) => q771 s x h5 a3))
private theorem q1131 (s : Local) : ¬p255 s → ¬p286 s → p57 s → ¬p56 s → ¬p16 s → p189 s → p332 s → ¬p945 s → p337 s → p54 s → ¬p453 s → p222 s → p75 s → p331 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
  let h0 := C (q908 s (fun (x : p1095 s) => q307 s x (C (fun (x : ¬p1159 s) => q907 s x a0))))
  let h1 := C (q635 s (q279 s (C (fun (x : ¬p1153 s) => q876 s x a0))))
  let h2 := C (q678 s (fun (x : p775 s) => q293 s x (C (fun (x : ¬p1157 s) => q720 s x a0))))
  let h3 := fun (x : p279 s) => q1130 s x h1 a4 a2 a3 a6 a7 (C (fun (x : ¬p1156 s) => q711 s x a0)) (C (fun (x : ¬p1151 s) => q811 s x a0)) a12 a9 a10 h0 a11 a1 a13
  let h4 := C (q664 s (fun (x : p383 s) => q108 s x (C (fun (x : ¬p1238 s) => q665 s x h3))))
  let h5 := q471 s (q43 s (C (fun (x : ¬p358 s) => q468 s x a4 h4))) a3
  let h6 := q6 s (C (fun (x : ¬p430 s) => q345 s x (q398 s a10 h5)))
  q1033 s h3 h2 (C (fun (x : ¬p1034 s) => q613 s x (fun (x : p220 s) => q1053 s h3 x a5) a11)) a8 (C (q964 s h6)) a6
private theorem q1132 (s : Local) : p279 s → p255 s → p332 s → ¬p945 s → p222 s → ¬p286 s → p331 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (fun (x : ¬p250 s) => q641 s (q282 s (C (fun (x : ¬p1253 s) => q879 s x a5 a0))) x a1)
  let h1 := C (fun (x : ¬p1034 s) => q613 s x (fun (x : p220 s) => q1088 s a6 a0 (C (q669 s a3)) x (q64 s a2)) a4)
  let h2 := C (fun (x : ¬p1112 s) => q370 s x (C (fun (x : ¬p248 s) => q534 s (q65 s a2) x h0)))
  let h3 := C (fun (x : ¬p278 s) => q774 s (fun (x : p1221 s) => q168 s x h2) x (C (fun (x : ¬p274 s) => q419 s (q27 s a6) x a0)))
  let h4 := C (fun (x : ¬p1124 s) => q559 s x (C (fun (x : ¬p254 s) => q864 s (fun (x : p1143 s) => q271 s x h1) x h0)))
  q849 s (fun (x : p1242 s) => q246 s x h4) h3
private theorem q1133 (s : Local) : ¬p279 s → p75 s → p57 s → ¬p56 s → p958 s → p1156 s → ¬p16 s → ¬p256 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  let h0 := C (q664 s (fun (x : p383 s) => q108 s x (C (fun (x : ¬p1238 s) => q665 s x a0))))
  let h1 := C (fun (x : ¬p358 s) => q468 s x a6 h0)
  let h2 := C (fun (x : ¬p459 s) => q786 s x (q471 s (q43 s h1) a3) a2)
  let h3 := C (fun (x : ¬p1230 s) => q625 s x a0)
  let h4 := C (fun (x : ¬p1150 s) => q715 s x a7 (C (q666 s (q109 s h3))))
  let h5 := C (q601 s (fun (x : p343 s) => q94 s x (C (fun (x : ¬p1234 s) => q621 s x a0))))
  let h6 := C (fun (x : ¬p136 s) => q930 s (q331 s a4 a5 h4 h1 (C (fun (x : ¬p354 s) => q668 s x a6 h5))) x (C (q609 s (q95 s h3))))
  q579 s (q159 s h2) (fun (x : p88 s) => q1045 s h6 x (fun (x : p765 s) => q289 s x a5) (q114 s h1)) a1
private theorem q1134 (s : Local) : ¬p286 s → p57 s → ¬p16 s → ¬p56 s → p332 s → ¬p945 s → p337 s → p75 s → p54 s → ¬p453 s → p222 s → p279 s → p331 s → p189 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
  q1132 s a11 (C (fun (x : ¬p255 s) => q1131 s x a0 a1 a3 a2 a13 a4 a5 a6 a8 a9 a10 a7 a12)) a4 a5 a10 a0 a12
private theorem q1135 (s : Local) : p254 s → p277 s → ¬p16 s → p286 s → False := fun a0 a1 a2 a3 =>
  let h0 := q849 s (fun (x : p1242 s) => q246 s x (C (fun (x : ¬p1124 s) => q559 s x a0)))
  let h1 := q809 s (fun (x : p1241 s) => q192 s x (C (fun (x : ¬p1114 s) => q443 s x a0)))
  let h2 := C (q342 s (fun (x : p321 s) => q14 s x (C (fun (x : ¬p1212 s) => q378 s x h1 a1))))
  q564 s (fun (x : p352 s) => q78 s x (C (fun (x : ¬p1225 s) => q577 s x h0 a3))) a2 h2
private theorem q1136 (s : Local) : ¬p1023 s → ¬p16 s → ¬p56 s → ¬p945 s → p1156 s → p222 s → p1058 s → p1059 s → p1056 s → p1050 s → p1051 s → ¬p935 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
  let h0 := fun (x : p353 s) => q1129 s x a0 a4 a3 a2 a7 a8 a6 a9 a5 a10 a1
  let h1 := fun (x : p1165 s) => q303 s x a8
  let h2 := C (q669 s a3)
  let h3 := C (fun (x : ¬p335 s) => q945 s x h0)
  let h4 := q627 s h0 a1
  let h5 := q20 s h3
  let h6 := C (fun (x : ¬p331 s) => q385 s x h4)
  let h7 := C (fun (x : ¬p332 s) => q514 s x h4)
  let h8 := C (q523 s (q62 s h3))
  let h9 := C (q520 s (q60 s (C (fun (x : ¬p334 s) => q388 s x h4))))
  let h10 := C (q416 s (q26 s (C (fun (x : ¬p338 s) => q414 s x h4))))
  let h11 := C (q423 s (q28 s (C (fun (x : ¬p339 s) => q422 s x h4))))
  let h12 := C (fun (x : ¬p279 s) => q1133 s x h8 h11 a2 (C (fun (x : ¬p958 s) => q988 s x (fun (x : p985 s) => q302 s x a6))) a4 a1 (fun (x : p256 s) => q1104 s x a1 h2 a5 h1))
  let h13 := fun (x : p343 s) => q92 s x (C (fun (x : ¬p1034 s) => q613 s x (fun (x : p220 s) => q1088 s h6 h12 h2 x a0) a5))
  let h14 := q115 s (C (fun (x : ¬p354 s) => q668 s x a1 (C (q601 s h13))))
  let h15 := C (fun (x : ¬p286 s) => q1134 s x h11 a1 a2 h7 a3 (C (fun (x : ¬p337 s) => q407 s x h4)) h8 h10 h5 a5 h12 h6 (C (q629 s a11)))
  let h16 := C (q1017 s (C (fun (x : ¬p1256 s) => q1016 s x (fun (x : p1265 s) => q305 s x a8))) h15)
  let h17 := fun (x : p254 s) => q1135 s x (C (fun (x : ¬p277 s) => q540 s (q66 s h7) x h12)) a1 h15
  let h18 := q300 s (C (fun (x : ¬p1264 s) => q894 s x (C (fun (x : ¬p284 s) => q688 s h14 x h15))))
  let h19 := q308 s (C (fun (x : ¬p1275 s) => q1044 s x (C (q397 s h5)) (C (q626 s h0)) h9 h16 h15))
  q696 s h18 h17 (C (fun (x : ¬p259 s) => q898 s h1 x (C (q720 s h19))))
private theorem q1137 (s : Local) : p1146 s → ¬p188 s → p204 s → p243 s → p93 s → p39 s → p54 s → p222 s → ¬p107 s → ¬p47 s → ¬p16 s → p286 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
  let h0 := C (fun (x : ¬p1245 s) => q688 s x (q894 s (fun (x : p1264 s) => q300 s x a0)) a11)
  let h1 := q668 s (fun (x : p354 s) => q115 s x h0) a10
  let h2 := q429 s (fun (x : p454 s) => q187 s x h0) a9
  let h3 := C (fun (x : ¬p641 s) => q927 s x (q608 s (fun (x : p654 s) => q265 s x h0) a8) a4)
  let h4 := fun (x : p948 s) => q324 s x a0 (C (fun (x : ¬p1141 s) => q806 s x (fun (x : p253 s) => q1052 s h1 x a7) a3)) (C (fun (x : ¬p448 s) => q781 s x h2 a6)) (C (fun (x : ¬p443 s) => q392 s x h2 a5)) h3
  let h5 := q552 s (q69 s (C (fun (x : ¬p342 s) => q545 s x h1))) a1
  q887 s h4 h5 a2
private theorem q1138 (s : Local) : p286 s → p39 s → ¬p16 s → ¬p1165 s → p222 s → p204 s → ¬p107 s → ¬p47 s → ¬p278 s → ¬p1265 s → ¬p1235 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
  let h0 := fun (x : p464 s) => q190 s x (C (fun (x : ¬p1246 s) => q702 s x (C (fun (x : ¬p290 s) => q905 s a9 x a0))))
  let h1 := q273 s (C (fun (x : ¬p1243 s) => q868 s x (C (fun (x : ¬p281 s) => q645 s a10 x a0))))
  let h2 := q564 s (fun (x : p352 s) => q78 s x (C (fun (x : ¬p1225 s) => q577 s x a8 a0))) a2
  let h3 := C (fun (x : ¬p321 s) => q342 s x h2)
  let h4 := C (q373 s (q13 s (C (fun (x : ¬p328 s) => q372 s x h2))))
  let h5 := fun (x : p1146 s) => q1137 s x (q358 s (q9 s h3)) a5 (C (q368 s (q12 s h3))) (C (q343 s (q5 s h3))) a1 h4 a4 a6 a7 a2 a0
  let h6 := C (fun (x : ¬p12 s) => q1052 s x (C (fun (x : ¬p253 s) => q695 s h5 x (C (q897 s a3)))) a4)
  let h7 := q898 s a3 (q696 s h5 (q618 s h1))
  let h8 := C (fun (x : ¬p284 s) => q688 s (q115 s (C (fun (x : ¬p354 s) => q668 s x a2 h6))) x a0)
  let h9 := C (fun (x : ¬p43 s) => q392 s (fun (x : p443 s) => q173 s x (C (fun (x : ¬p1234 s) => q623 s x h8))) x a1)
  let h10 := C (fun (x : ¬p293 s) => q910 s (fun (x : p1275 s) => q308 s x (C (fun (x : ¬p1157 s) => q720 s x h7))) x a0)
  let h11 := q480 s (fun (x : p476 s) => q206 s x (C (fun (x : ¬p1267 s) => q742 s x h10)))
  q436 s h0 h11 h9
private theorem q1139 (s : Local) : ¬p54 s → ¬p915 s → ¬p16 s → ¬p286 s → False := fun a0 a1 a2 a3 =>
  let h0 := C (fun (x : ¬p485 s) => q469 s x a0)
  let h1 := C (fun (x : ¬p480 s) => q371 s x a0)
  let h2 := q468 s (fun (x : p358 s) => q43 s x h0) a2
  let h3 := C (fun (x : ¬p1280 s) => q943 s x (q729 s (q203 s h0) a3))
  let h4 := C (fun (x : ¬p381 s) => q505 s x h2)
  let h5 := C (fun (x : ¬p389 s) => q508 s x h2)
  let h6 := C (fun (x : ¬p205 s) => q990 s (q341 s h3 h5 h4 h1 (C (fun (x : ¬p486 s) => q489 s x a0))) x (C (q450 s a1)))
  let h7 := C (fun (x : ¬p690 s) => q624 s x (C (fun (x : ¬p92 s) => q413 s (q25 s h1) x (C (fun (x : ¬p115 s) => q1109 s a0 x h4 h5 h3)))))
  q991 s (q209 s (C (fun (x : ¬p489 s) => q795 s x a0))) (q984 s (q1022 s h7)) h6
private theorem q1140 (s : Local) : ¬p276 s → ¬p795 s → ¬p16 s → ¬p46 s → False := q1139 (mirror (rotate s 1))
private theorem q1141 (s : Local) : ¬p243 s → p204 s → ¬p915 s → p1156 s → ¬p16 s → ¬p256 s → ¬p286 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := q816 s (fun (x : p1251 s) => q204 s x (C (fun (x : ¬p1115 s) => q465 s x a0))) a6
  let h1 := q482 s (q48 s (C (fun (x : ¬p1110 s) => q374 s x a0)))
  q936 s (fun (x : p958 s) => q1119 s h0 x a3 a4 a5) (q452 s a2 h1) a1
private theorem q1142 (s : Local) : ¬p254 s → p247 s → p273 s → ¬p1032 s → ¬p1242 s → p222 s → p259 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := q894 s (fun (x : p1264 s) => q300 s x (C (fun (x : ¬p1146 s) => q696 s x a0 a6)))
  let h1 := q168 s (C (fun (x : ¬p1221 s) => q773 s x (q848 s a4 h0) a2))
  let h2 := C (fun (x : ¬p217 s) => q555 s (q243 s (C (fun (x : ¬p1142 s) => q846 s x a0 a1))) x a5)
  let h3 := fun (x : p1131 s) => q181 s x (C (fun (x : ¬p1013 s) => q406 s x (C (fun (x : ¬p221 s) => q825 s a3 x h2))))
  q369 s h1 (q802 s h3) a1
private theorem q1143 (s : Local) : p352 s → ¬p1242 s → p1151 s → p1156 s → ¬p16 s → ¬p1232 s → p259 s → p255 s → p204 s → ¬p945 s → ¬p1132 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
  let h0 := fun (x : p665 s) => q276 s x a3
  let h1 := C (fun (x : ¬p251 s) => q827 s a10 x (C (fun (x : ¬p247 s) => q572 s (q77 s a0) x a7)))
  let h2 := C (q955 s (fun (x : p445 s) => q146 s x (C (fun (x : ¬p554 s) => q1071 s x a4 h0 a1))))
  let h3 := q169 s (C (fun (x : ¬p651 s) => q797 s x (fun (x : p105 s) => q1099 s x a4 a1 h0)))
  let h4 := q612 s (q268 s (C (fun (x : ¬p1143 s) => q865 s x h1)))
  let h5 := C (fun (x : ¬p285 s) => q1030 s x (C (q776 s h3)) h2 a2 (C (fun (x : ¬p958 s) => q936 s x (q671 s a9 h4) a8)) a3)
  let h6 := C (fun (x : ¬p277 s) => q576 s (q78 s a0) x h5)
  let h7 := q273 s (C (fun (x : ¬p1243 s) => q868 s x (C (fun (x : ¬p281 s) => q829 s a5 x h6))))
  let h8 := q300 s (C (fun (x : ¬p1264 s) => q894 s x (C (fun (x : ¬p284 s) => q848 s a1 x h6))))
  q618 s h7 (C (fun (x : ¬p254 s) => q696 s h8 x a6))
private theorem q1144 (s : Local) : p276 s → ¬p281 s → p255 s → ¬p1132 s → ¬p1212 s → ¬p286 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := q183 s (C (fun (x : ¬p1231 s) => q804 s x a1 (C (fun (x : ¬p274 s) => q377 s a4 x a0))))
  let h1 := C (fun (x : ¬p247 s) => q572 s (q253 s (C (fun (x : ¬p1252 s) => q854 s x a5 a0))) x a2)
  q412 s h0 (C (fun (x : ¬p251 s) => q827 s a3 x h1))
private theorem q1145 (s : Local) : ¬p276 s → p329 s → ¬p56 s → ¬p16 s → False := fun a0 a1 a2 a3 =>
  let h0 := C (q597 s (fun (x : p382 s) => q86 s x (C (fun (x : ¬p1228 s) => q598 s x a0))))
  let h1 := q471 s (q43 s (C (fun (x : ¬p358 s) => q468 s x a3 h0))) a2
  q786 s (fun (x : p459 s) => q1023 s x (C (fun (x : ¬p795 s) => q1140 s a0 x a3 h1))) h1 (C (q383 s (q16 s a1)))
private theorem q1146 (s : Local) : ¬p1242 s → p259 s → p222 s → p255 s → ¬p1132 s → ¬p286 s → ¬p56 s → p1156 s → ¬p16 s → p204 s → p1151 s → ¬p1232 s → ¬p945 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
  let h0 := q564 s (fun (x : p352 s) => q1143 s x a0 a10 a7 a8 a11 a1 a3 a9 a12 a4) a8
  let h1 := C (fun (x : ¬p321 s) => q342 s x h0)
  let h2 := C (fun (x : ¬p276 s) => q1145 s x (C (fun (x : ¬p329 s) => q382 s x h0)) a6 a8)
  let h3 := q14 s h1
  let h4 := C (fun (x : ¬p1243 s) => q868 s x (C (fun (x : ¬p281 s) => q1144 s h2 x a3 a4 h3 a5)))
  let h5 := C (fun (x : ¬p247 s) => q572 s (q253 s (C (fun (x : ¬p1252 s) => q854 s x a5 h2))) x a3)
  let h6 := C (fun (x : ¬p1032 s) => q1142 s (q618 s (q273 s h4)) h5 (C (q376 s h3)) x a0 a2 a1)
  let h7 := C (fun (x : ¬p923 s) => q526 s x (q358 s (q9 s h1)) (C (fun (x : ¬p190 s) => q610 s (q269 s h4) x (C (q669 s a12)))))
  q225 s h6 h7
private theorem q1147 (s : Local) : p255 s → p207 s → p243 s → p222 s → p39 s → ¬p16 s → p204 s → ¬p945 s → ¬p1132 s → ¬p56 s → p353 s → ¬p1232 s → ¬p1165 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
  let h0 := C (fun (x : ¬p1156 s) => q1006 s x a12)
  let h1 := C (q669 s a7)
  let h2 := q828 s a8
  let h3 := fun (x : p1265 s) => q306 s x h0
  let h4 := fun (x : p256 s) => q1104 s x a5 h1 a3 a12
  let h5 := fun (x : p286 s) => q1138 s x a4 a5 a12 a3 a6 (q634 s (fun (x : p665 s) => q276 s x h0)) (q458 s (fun (x : p465 s) => q195 s x h0)) (q830 s a11) h3 (q101 s a10)
  let h6 := C (fun (x : ¬p1242 s) => q1146 s x (C (fun (x : ¬p259 s) => q898 s a12 x a0)) a3 a0 a8 h5 a9 h0 a5 a6 (C (fun (x : ¬p1151 s) => q812 s x h4 a2)) a11 a7)
  let h7 := q241 s h6
  let h8 := q246 s h6
  let h9 := C (fun (x : ¬p958 s) => q936 s x (q671 s a7 (q553 s h7)) a6)
  let h10 := C (fun (x : ¬p1143 s) => q864 s x (q559 s h8) (C (fun (x : ¬p250 s) => q641 s (q100 s a10) x a0)))
  let h11 := fun (x : p354 s) => q113 s x (C (fun (x : ¬p1145 s) => q681 s x (q558 s h8 h2) a0))
  let h12 := C (fun (x : ¬p273 s) => q1119 s x h9 h0 a5 h4)
  let h13 := C (fun (x : ¬p244 s) => q466 s (q204 s (C (fun (x : ¬p1251 s) => q816 s x h5 h12))) x a0)
  let h14 := q358 s (q162 s (C (fun (x : ¬p1121 s) => q768 s x h2 h13)))
  let h15 := C (fun (x : ¬p923 s) => q526 s x h14 (C (fun (x : ¬p190 s) => q610 s (q268 s h10) x h1)))
  let h16 := C (fun (x : ¬p221 s) => q825 s (fun (x : p1032 s) => q225 s x h15) x (C (fun (x : ¬p217 s) => q555 s (q244 s h6) x a3)))
  q1121 s h11 (fun (x : p1131 s) => q181 s x (C (fun (x : ¬p1013 s) => q406 s x h16))) (C (fun (x : ¬p949 s) => q889 s x (q552 s h7 h14) a1)) (C (q903 s h3)) h12 a5
private theorem q1148 (s : Local) : ¬p958 s → ¬p985 s → False := fun a0 a1 =>
  q988 s a0 a1
private theorem q1149 (s : Local) : ¬p285 s → p1058 s → ¬p468 s → p1157 s → p1159 s → False := fun a0 a1 a2 a3 a4 =>
  q1048 s a1 a3 a2 (C (fun (x : ¬p1250 s) => q718 s x a0)) (C (fun (x : ¬p1258 s) => q728 s x a0)) a4 (C (fun (x : ¬p1251 s) => q815 s x a0))
private theorem q1150 (s : Local) : ¬p924 s → p1058 s → p1056 s → ¬p255 s → ¬p16 s → ¬p945 s → ¬p188 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (fun (x : ¬p957 s) => q929 s x (q670 s a5 (q552 s a0 a6)))
  q1124 s a3 a2 h0 a4 a1
private theorem q1151 (s : Local) : ¬p564 s → p430 s → p432 s → ¬p9 s → ¬p250 s → ¬p543 s → ¬p80 s → False := q1150 (mirror (rotate s 9))
private theorem q1152 (s : Local) : ¬p188 s → ¬p16 s → p1056 s → p1058 s → ¬p255 s → ¬p945 s → p54 s → p285 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  let h0 := C (fun (x : ¬p1157 s) => q720 s x a4)
  let h1 := fun (x : p665 s) => q274 s x a2
  let h2 := fun (x : p1242 s) => q241 s x (C (fun (x : ¬p924 s) => q1150 s x a3 a2 a4 a1 a5 a0))
  let h3 := fun (x : p105 s) => q1099 s x a1 h2 h1
  let h4 := C (q955 s (fun (x : p445 s) => q146 s x (C (fun (x : ¬p554 s) => q1071 s x a1 h1 h2))))
  let h5 := C (q822 s (fun (x : p545 s) => q214 s x (C (fun (x : ¬p654 s) => q607 s x h3))))
  let h6 := C (q978 s (q169 s (C (fun (x : ¬p651 s) => q797 s x h3))))
  let h7 := C (fun (x : ¬p458 s) => q784 s x (fun (x : p46 s) => q1089 s h0 a7 h5 x (fun (x : p465 s) => q193 s x a2)) a6)
  q1028 s a3 h0 (C (fun (x : ¬p1151 s) => q811 s x a4)) h7 h4 h6
private theorem q1153 (s : Local) : ¬p16 s → ¬p1045 s → ¬p468 s → False := fun a0 a1 a2 =>
  let h0 := fun (x : p225 s) => q1098 s x a0 a2 a1
  let h1 := C (fun (x : ¬p1059 s) => q901 s x h0)
  let h2 := q790 s a2
  let h3 := q288 s (C (fun (x : ¬p1054 s) => q884 s x h0))
  let h4 := C (fun (x : ¬p1156 s) => q1069 s x a0 a1 a2)
  let h5 := C (q675 s a1)
  let h6 := C (fun (x : ¬p1058 s) => q896 s x h0)
  let h7 := C (fun (x : ¬p1056 s) => q707 s x h0)
  let h8 := C (fun (x : ¬p1051 s) => q810 s x h0)
  let h9 := C (fun (x : ¬p1023 s) => q1136 s x a0 h2 h3 h4 h5 h6 h1 h7 (C (fun (x : ¬p1050 s) => q709 s x h0)) h8 (q275 s (C (fun (x : ¬p1053 s) => q875 s x h0))))
  let h10 := C (q895 s (fun (x : p985 s) => q302 s x h6))
  let h11 := q194 s h8
  let h12 := fun (x : p1165 s) => q303 s x h7
  let h13 := C (q347 s (fun (x : p432 s) => q141 s x h9))
  let h14 := fun (x : p1232 s) => q230 s x h9
  let h15 := C (fun (x : ¬p353 s) => q627 s x a0 (C (q514 s (fun (x : p332 s) => q64 s x h9))))
  let h16 := fun (x : p286 s) => q1138 s x h13 a0 h12 h5 h10 (q634 s (fun (x : p665 s) => q276 s x h4)) (q458 s (fun (x : p465 s) => q195 s x h4)) (q830 s h14) (fun (x : p1265 s) => q306 s x h4) (q101 s h15)
  let h17 := C (fun (x : ¬p243 s) => q1141 s x h10 h11 h4 a0 (fun (x : p256 s) => q1104 s x a0 (C (q669 s h3)) h5 h12) h16)
  let h18 := fun (x : p1132 s) => q229 s x h9
  let h19 := fun (x : p255 s) => q1147 s x (C (q900 s (fun (x : p995 s) => q304 s x h1))) h17 h5 h13 a0 h10 h3 h18 h2 h15 h14 h12
  let h20 := C (fun (x : ¬p1159 s) => q907 s x h19)
  let h21 := C (fun (x : ¬p188 s) => q1152 s x a0 h7 h6 h19 h3 (C (fun (x : ¬p54 s) => q1139 s x h11 a0 h16)) (C (fun (x : ¬p285 s) => q1149 s x h6 a2 (C (fun (x : ¬p1157 s) => q720 s x h19)) h20)))
  let h22 := C (fun (x : ¬p912 s) => q358 s x h21)
  let h23 := C (fun (x : ¬p251 s) => q827 s h18 x (C (fun (x : ¬p247 s) => q767 s (fun (x : p1121 s) => q162 s x h22) x h17)))
  let h24 := C (q929 s (fun (x : p957 s) => q1124 s h19 h7 x a0 h6))
  let h25 := C (fun (x : ¬p191 s) => q611 s (q268 s (C (fun (x : ¬p1143 s) => q865 s x h23))) x (C (fun (x : ¬p193 s) => q670 s h3 x h24)))
  let h26 := q826 s (fun (x : p1032 s) => q225 s x (C (fun (x : ¬p923 s) => q527 s x h25)))
  let h27 := q531 s (fun (x : p1020 s) => q80 s x (C (fun (x : ¬p902 s) => q583 s x h21))) h26
  let h28 := C (fun (x : ¬p1009 s) => q503 s x h27 (C (q908 s (fun (x : p1095 s) => q307 s x h20))))
  let h29 := C (q721 s (q119 s (C (fun (x : ¬p1150 s) => q714 s x h19))))
  let h30 := C (fun (x : ¬p1010 s) => q365 s x (q765 s (fun (x : p1021 s) => q160 s x h22) h26) h29)
  q744 s (fun (x : p990 s) => q126 s x h28) (C (fun (x : ¬p182 s) => q481 s (q46 s h30) x (C (fun (x : ¬p184 s) => q451 s h11 x h24))))
private theorem q1154 (s : Local) : ¬p217 s → ¬p712 s → ¬p1135 s → False := q1153 (rotate s 7)
private theorem q1155 (s : Local) : ¬p250 s → ¬p823 s → ¬p1246 s → False := q1153 (rotate s 8)
private theorem q1156 (s : Local) : ¬p283 s → ¬p934 s → ¬p357 s → False := q1153 (rotate s 9)
private theorem q1157 (s : Local) : ¬p16 s → ¬p665 s → ¬p1242 s → False := q1153 (mirror (rotate s 1))
private theorem q1158 (s : Local) : ¬p49 s → ¬p776 s → ¬p353 s → False := q1153 (mirror (rotate s 2))
private theorem q1159 (s : Local) : ¬p250 s → ¬p443 s → ¬p1020 s → False := q1153 (mirror (rotate s 9))
private theorem q1160 (s : Local) : ¬p283 s → ¬p554 s → ¬p1131 s → False := q1153 (mirror (rotate s 0))
private theorem q1161 (s : Local) : p934 s → p259 s → p280 s → ¬p47 s → p16 s → p39 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := C (fun (x : ¬p454 s) => q429 s x a3 (C (fun (x : ¬p43 s) => q392 s (fun (x : p443 s) => q170 s x a0) x a5)))
  let h1 := C (fun (x : ¬p364 s) => q692 s x (C (fun (x : ¬p14 s) => q426 s (fun (x : p345 s) => q29 s x h0) x a4)))
  let h2 := C (fun (x : ¬p1136 s) => q654 s x (q865 s (fun (x : p1143 s) => q268 s x a0)) a1)
  let h3 := C (fun (x : ¬p1246 s) => q702 s x (C (fun (x : ¬p290 s) => q882 s (fun (x : p1263 s) => q285 s x h2) x a2)))
  q117 s h1 h3
private theorem q1162 (s : Local) : p554 s → p7 s → p286 s → ¬p221 s → p250 s → p225 s → False := q1161 (mirror (rotate s 9))
private theorem q1163 (s : Local) : ¬p59 s → p55 s → p389 s → False := fun a0 a1 a2 =>
  q57 s a2 (C (fun (x : ¬p498 s) => q510 s x a0 a1))
private theorem q1164 (s : Local) : ¬p8 s → p10 s → p432 s → False := q1163 (mirror (rotate s 2))
private theorem q1165 (s : Local) : ¬p58 s → p54 s → p389 s → False := fun a0 a1 a2 =>
  q57 s a2 (C (fun (x : ¬p498 s) => q509 s x a0 a1))
private theorem q1166 (s : Local) : ¬p259 s → p255 s → p1056 s → False := q1165 (rotate s 7)
private theorem q1167 (s : Local) : ¬p292 s → p288 s → p1167 s → False := q1165 (rotate s 8)
private theorem q1168 (s : Local) : ¬p25 s → p21 s → p1278 s → False := q1165 (rotate s 9)
private theorem q1169 (s : Local) : ¬p7 s → p9 s → p432 s → False := q1165 (mirror (rotate s 2))
private theorem q1170 (s : Local) : ¬p73 s → p75 s → p654 s → False := q1165 (mirror (rotate s 4))
private theorem q1171 (s : Local) : ¬p241 s → p243 s → p1210 s → False := q1165 (mirror (rotate s 0))
private theorem q1172 (s : Local) : ¬p241 s → p243 s → p1210 s → False := fun a0 a1 a2 =>
  q1171 s a0 a1 a2
private theorem q1173 (s : Local) : p75 s → ¬p73 s → p654 s → False := fun a0 a1 a2 =>
  q1170 s a1 a0 a2
private theorem q1174 (s : Local) : p85 s → ¬p65 s → p319 s → p1210 s → p1119 s → p1112 s → p1218 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  q314 s (C (fun (x : ¬p518 s) => q918 s x a1 a0)) a5 a4 a6 a3 a2
private theorem q1175 (s : Local) : p259 s → ¬p47 s → p39 s → ¬p16 s → p286 s → ¬p254 s → ¬p251 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := q883 s (fun (x : p1263 s) => q285 s x (C (fun (x : ¬p1136 s) => q654 s x a6 a0)))
  let h1 := q627 s (fun (x : p353 s) => q101 s x (C (fun (x : ¬p1235 s) => q645 s x h0 a4))) a3
  let h2 := q894 s (fun (x : p1264 s) => q300 s x (C (fun (x : ¬p1146 s) => q696 s x a5 a0)))
  let h3 := q429 s (fun (x : p454 s) => q187 s x (C (fun (x : ¬p1245 s) => q688 s x h2 a4))) a1
  q19 s (C (fun (x : ¬p334 s) => q388 s x h1)) (C (fun (x : ¬p443 s) => q392 s x h3 a2))
private theorem q1176 (s : Local) : ¬p47 s → ¬p221 s → ¬p254 s → ¬p923 s → ¬p1045 s → p39 s → ¬p16 s → p255 s → p286 s → ¬p251 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
  let h0 := q589 s (q161 s (C (q1153 s a6 a4)))
  let h1 := C (q707 s (q1166 s (fun (x : p259 s) => q1175 s x a0 a5 a6 a8 a2 a9) a7))
  let h2 := C (fun (x : ¬p1034 s) => q614 s x a1 (C (fun (x : ¬p223 s) => q676 s a4 x h1)))
  let h3 := C (fun (x : ¬p1235 s) => q645 s x (q868 s (fun (x : p1243 s) => q272 s x h2)) a8)
  let h4 := C (q1155 s (q864 s (fun (x : p1143 s) => q271 s x h2) a2) (q220 s (C (q985 s a3))))
  let h5 := C (fun (x : ¬p356 s) => q453 s x a6 (C (q691 s (fun (x : p364 s) => q117 s x h4))))
  let h6 := C (fun (x : ¬p445 s) => q778 s x (q437 s (fun (x : p464 s) => q190 s x h4)) (C (fun (x : ¬p46 s) => q398 s (fun (x : p453 s) => q177 s x h3) x a5)))
  q549 s (q146 s h6) (q568 s (q74 s h5) h0) (C (q520 s (fun (x : p543 s) => q216 s x h2)))
private theorem q1177 (s : Local) : ¬p1225 s → p39 s → ¬p1045 s → ¬p16 s → p255 s → p286 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := C (fun (x : ¬p1232 s) => q830 s x (C (fun (x : ¬p278 s) => q577 s a0 x a5)))
  let h1 := fun (x : p254 s) => q1135 s x (C (fun (x : ¬p277 s) => q576 s a0 x (C (q4 s a5)))) a3 a5
  let h2 := q530 s (q230 s h0)
  let h3 := C (fun (x : ¬p47 s) => q1176 s x h2 h1 (q227 s h0) a2 a1 a3 a4 a5 (q535 s (q231 s h0)))
  let h4 := C (fun (x : ¬p465 s) => q458 s x h3)
  let h5 := C (fun (x : ¬p364 s) => q691 s x (q453 s (fun (x : p356 s) => q39 s x h4) a3))
  let h6 := C (fun (x : ¬p223 s) => q676 s a2 x (C (q707 s (q193 s h4))))
  q864 s (fun (x : p1143 s) => q271 s x (C (fun (x : ¬p1034 s) => q614 s x h2 h6))) h1 (C (fun (x : ¬p250 s) => q1155 s x (q223 s h0) (q117 s h5)))
private theorem q1178 (s : Local) : p254 s → ¬p47 s → p39 s → ¬p16 s → p286 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (fun (x : ¬p665 s) => q1157 s a3 x (fun (x : p1242 s) => q246 s x (C (fun (x : ¬p1124 s) => q559 s x a0))))
  let h1 := q868 s (fun (x : p1243 s) => q273 s x (C (fun (x : ¬p1134 s) => q618 s x a0)))
  let h2 := q627 s (fun (x : p353 s) => q101 s x (C (fun (x : ¬p1235 s) => q645 s x h1 a4))) a3
  let h3 := C (fun (x : ¬p463 s) => q403 s x (q782 s (fun (x : p456 s) => q174 s x h0) a1) a2)
  q21 s (C (fun (x : ¬p336 s) => q402 s x h2)) h3
private theorem q1179 (s : Local) : p332 s → ¬p254 s → ¬p47 s → ¬p1045 s → p39 s → ¬p16 s → p255 s → p286 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  q1176 s a2 (q530 s (q64 s a0)) a1 (q63 s a0) a3 a4 a5 a6 a7 (q535 s (q65 s a0))
private theorem q1180 (s : Local) : p225 s → ¬p47 s → p255 s → ¬p16 s → ¬p1045 s → p39 s → p286 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := fun (x : p254 s) => q1178 s x a1 a5 a3 a6
  let h1 := C (fun (x : ¬p223 s) => q676 s a4 x a0)
  let h2 := C (q669 s (q288 s (C (q998 s a4))))
  let h3 := q564 s (fun (x : p352 s) => q78 s x (C (fun (x : ¬p1225 s) => q1177 s x a5 a4 a3 a2 a6))) a3
  let h4 := C (fun (x : ¬p353 s) => q627 s x a3 (C (q514 s (fun (x : p332 s) => q1179 s x h0 a1 a4 a5 a3 a2 a6))))
  let h5 := q101 s h4
  let h6 := q363 s (q11 s (C (fun (x : ¬p321 s) => q342 s x h3)))
  let h7 := q113 s (C (fun (x : ¬p354 s) => q668 s x a3 (C (fun (x : ¬p12 s) => q1067 s x h1 h2))))
  let h8 := q272 s (C (fun (x : ¬p1243 s) => q868 s x (C (fun (x : ¬p281 s) => q645 s h5 x a6))))
  let h9 := C (fun (x : ¬p665 s) => q1157 s a3 x (fun (x : p1242 s) => q244 s x (C (fun (x : ¬p1024 s) => q556 s x h6 h1))))
  let h10 := C (fun (x : ¬p1167 s) => q734 s x (q712 s (q276 s h9) (q682 s h7 h0)))
  let h11 := q708 s (q274 s h9) (q677 s a4 (q615 s h8))
  q1120 s h3 (C (fun (x : ¬p1069 s) => q939 s x h11)) (C (fun (x : ¬p1267 s) => q1019 s x (fun (x : p1276 s) => q311 s x h10))) (q782 s (fun (x : p456 s) => q174 s x h9) a1) (q717 s (q278 s h9) (q646 s h5))
private theorem q1181 (s : Local) : ¬p47 s → p255 s → ¬p16 s → p286 s → p39 s → ¬p1045 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := fun (x : p225 s) => q1180 s x a0 a1 a2 a5 a4 a3
  let h1 := C (fun (x : ¬p1056 s) => q707 s x h0)
  let h2 := C (q514 s (fun (x : p332 s) => q1179 s x (fun (x : p254 s) => q1178 s x a0 a4 a2 a3) a0 a5 a4 a2 a1 a3))
  let h3 := fun (x : p1265 s) => q305 s x h1
  let h4 := C (q895 s (fun (x : p985 s) => q302 s x (C (fun (x : ¬p1058 s) => q896 s x h0))))
  q1138 s a3 a4 a2 (fun (x : p1165 s) => q303 s x h1) (C (q675 s a5)) h4 (q634 s (fun (x : p665 s) => q274 s x h1)) a0 (fun (x : p278 s) => q1011 s (C (fun (x : ¬p1225 s) => q1177 s x a4 a5 a2 a1 a3)) x (q906 s h3)) h3 (q101 s (C (fun (x : ¬p353 s) => q627 s x a2 h2)))
private theorem q1182 (s : Local) : p255 s → p39 s → p286 s → ¬p16 s → ¬p1045 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (fun (x : ¬p47 s) => q1181 s x a0 a3 a2 a1 a4)
  let h1 := q468 s (fun (x : p358 s) => q43 s x (C (fun (x : ¬p485 s) => q472 s x h0))) a3
  let h2 := q461 s (fun (x : p357 s) => q41 s x (C (fun (x : ¬p475 s) => q464 s x h0))) a3
  let h3 := q453 s (fun (x : p356 s) => q39 s x (C (fun (x : ¬p465 s) => q458 s x h0))) a3
  let h4 := q564 s (fun (x : p352 s) => q78 s x (C (fun (x : ¬p1225 s) => q1177 s x a1 a4 a3 a0 a2))) a3
  let h5 := C (q360 s (q10 s (C (fun (x : ¬p326 s) => q359 s x h4))))
  let h6 := C (fun (x : ¬p52 s) => q478 s (q45 s (C (fun (x : ¬p367 s) => q475 s x h3))) x h5)
  let h7 := C (fun (x : ¬p56 s) => q498 s (q50 s (C (fun (x : ¬p378 s) => q494 s x h2))) x h6)
  q511 s (q57 s (C (fun (x : ¬p389 s) => q508 s x h1))) h7
private theorem q1183 (s : Local) : p39 s → ¬p1045 s → ¬p16 s → p286 s → False := fun a0 a1 a2 a3 =>
  let h0 := fun (x : p255 s) => q1182 s x a0 a3 a2 a1
  let h1 := C (fun (x : ¬p1156 s) => q711 s x h0)
  let h2 := C (fun (x : ¬p293 s) => q910 s (fun (x : p1275 s) => q308 s x (C (fun (x : ¬p1157 s) => q720 s x h0))) x a3)
  let h3 := C (fun (x : ¬p1267 s) => q742 s x h2)
  let h4 := q480 s (fun (x : p476 s) => q206 s x h3)
  let h5 := C (fun (x : ¬p453 s) => q398 s x (q457 s (fun (x : p465 s) => q195 s x h1) h4) a0)
  let h6 := C (fun (x : ¬p290 s) => q905 s (fun (x : p1265 s) => q306 s x h1) x a3)
  let h7 := q648 s (fun (x : p363 s) => q104 s x (C (fun (x : ¬p1236 s) => q657 s x h6))) (q733 s (fun (x : p376 s) => q125 s x h3))
  let h8 := C (fun (x : ¬p354 s) => q667 s x (q395 s (fun (x : p335 s) => q20 s x h5) h7))
  let h9 := q436 s (fun (x : p464 s) => q190 s x (C (fun (x : ¬p1246 s) => q702 s x h6))) h4
  let h10 := q623 s (q173 s (C (fun (x : ¬p443 s) => q392 s x h9 a0)))
  q115 s h8 (C (fun (x : ¬p1245 s) => q688 s x h10 a3))
private theorem q1184 (s : Local) : p47 s → ¬p287 s → ¬p16 s → False := fun a0 a1 a2 =>
  let h0 := q468 s (fun (x : p358 s) => q43 s x (C (fun (x : ¬p485 s) => q472 s x a0))) a2
  let h1 := q461 s (fun (x : p357 s) => q41 s x (C (fun (x : ¬p475 s) => q464 s x a0))) a2
  let h2 := q717 s (q197 s (C (fun (x : ¬p465 s) => q458 s x a0))) a1
  let h3 := q741 s (q125 s (C (fun (x : ¬p376 s) => q730 s x h1))) h2
  q752 s (q131 s (C (fun (x : ¬p387 s) => q751 s x h0))) h3
private theorem q1185 (s : Local) : p287 s → ¬p47 s → ¬p16 s → False := q1184 (mirror (rotate s 1))
private theorem q1186 (s : Local) : p188 s → p255 s → ¬p1045 s → p286 s → ¬p16 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := q144 s (C (fun (x : ¬p432 s) => q347 s x (fun (x : p39 s) => q1182 s a1 x a3 a4 a2)))
  let h1 := q769 s (fun (x : p1121 s) => q162 s x (C (fun (x : ¬p912 s) => q358 s x a0)))
  let h2 := fun (x : p353 s) => q101 s x (C (fun (x : ¬p1235 s) => q645 s x (q542 s h0) a3))
  let h3 := q627 s h2 a4
  let h4 := C (fun (x : ¬p250 s) => q1159 s x (q19 s (C (fun (x : ¬p334 s) => q388 s x h3))) (fun (x : p1020 s) => q80 s x (C (fun (x : ¬p902 s) => q583 s x a0))))
  q411 s (q24 s (C (fun (x : ¬p331 s) => q385 s x h3))) h1 h4
private theorem q1187 (s : Local) : p255 s → ¬p1045 s → p286 s → ¬p16 s → False := fun a0 a1 a2 a3 =>
  let h0 := fun (x : p39 s) => q1182 s a0 x a2 a3 a1
  let h1 := C (fun (x : ¬p432 s) => q347 s x h0)
  let h2 := q589 s (q161 s (C (q1153 s a3 a1)))
  let h3 := C (q669 s (q288 s (C (q998 s a1))))
  let h4 := C (fun (x : ¬p352 s) => q564 s x a3 (C (q346 s (fun (x : p323 s) => q7 s x h1))))
  let h5 := C (fun (x : ¬p1235 s) => q645 s x (q542 s (q144 s h1)) a2)
  let h6 := fun (x : p254 s) => q1135 s x (C (fun (x : ¬p277 s) => q576 s (q78 s h4) x (C (q4 s a2)))) a3 a2
  let h7 := C (fun (x : ¬p934 s) => q610 s x (q526 s (q140 s h1) (fun (x : p188 s) => q1186 s x a0 a1 a2 a3)) h3)
  let h8 := q864 s (fun (x : p1143 s) => q268 s x h7) h6
  let h9 := fun (x : p564 s) => q240 s x (C (q1155 s h8 (q138 s h1)))
  q1151 s h9 (C (fun (x : ¬p430 s) => q345 s x h0)) h1 (q627 s (fun (x : p353 s) => q101 s x h5) a3) h8 (q137 s (C (fun (x : ¬p434 s) => q760 s x h0))) h2
private theorem q1188 (s : Local) : ¬p1045 s → p286 s → ¬p16 s → False := fun a0 a1 a2 =>
  let h0 := fun (x : p255 s) => q1187 s x a0 a1 a2
  let h1 := fun (x : p39 s) => q1183 s x a0 a2 a1
  let h2 := C (q520 s (q137 s (C (fun (x : ¬p434 s) => q760 s x h1))))
  let h3 := q542 s (q144 s (C (fun (x : ¬p432 s) => q347 s x h1)))
  let h4 := C (fun (x : ¬p289 s) => q904 s (fun (x : p1265 s) => q306 s x (C (fun (x : ¬p1156 s) => q711 s x h0))) x (C (q4 s a1)))
  let h5 := C (fun (x : ¬p1235 s) => q645 s x h3 a1)
  q1044 s (fun (x : p1275 s) => q308 s x (C (fun (x : ¬p1157 s) => q720 s x h0))) (C (q397 s (fun (x : p453 s) => q177 s x h5))) (C (q626 s (fun (x : p353 s) => q101 s x h5))) h2 h4 a1
private theorem q1189 (s : Local) : ¬p665 s → p46 s → ¬p16 s → False := q1188 (mirror (rotate s 1))
private theorem q1190 (s : Local) : ¬p188 s → p443 s → ¬p47 s → ¬p16 s → p286 s → p184 s → p190 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (fun (x : ¬p1045 s) => q1188 s x a4 a3)
  let h1 := C (fun (x : ¬p353 s) => q627 s x a3 (C (q388 s (fun (x : p334 s) => q19 s x a1))))
  let h2 := C (q1160 s (q891 s (fun (x : p1254 s) => q296 s x h0) (fun (x : p287 s) => q1185 s x a2 a3)) (fun (x : p554 s) => q234 s x h0))
  let h3 := C (fun (x : ¬p217 s) => q1154 s x (q148 s (C (fun (x : ¬p921 s) => q762 s x a0 a5))) (q100 s h1))
  q825 s (fun (x : p1032 s) => q225 s x (C (fun (x : ¬p923 s) => q526 s x a0 a6))) (q406 s (q181 s h2)) h3
private theorem q1191 (s : Local) : p192 s → ¬p47 s → ¬p16 s → p286 s → p39 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (fun (x : ¬p1045 s) => q1183 s a4 x a2 a3)
  let h1 := C (fun (x : ¬p443 s) => q392 s x (q429 s (fun (x : p454 s) => q184 s x h0) a1) a4)
  let h2 := C (fun (x : ¬p341 s) => q425 s x (q668 s (fun (x : p354 s) => q111 s x h0) a2))
  let h3 := C (fun (x : ¬p353 s) => q627 s x a2 (C (q388 s (fun (x : p334 s) => q19 s x h1))))
  let h4 := C (q1160 s (q891 s (fun (x : p1254 s) => q296 s x h0) (fun (x : p287 s) => q1185 s x a1 a2)) (fun (x : p554 s) => q234 s x h0))
  let h5 := C (fun (x : ¬p188 s) => q1190 s x h1 a1 a2 a3 (C (fun (x : ¬p184 s) => q432 s (q30 s h2) x a0)) (C (fun (x : ¬p190 s) => q610 s (q170 s h1) x a0)))
  let h6 := C (fun (x : ¬p912 s) => q358 s x h5)
  let h7 := C (fun (x : ¬p352 s) => q564 s x a2 (C (q342 s (fun (x : p321 s) => q9 s x h6))))
  let h8 := C (fun (x : ¬p1232 s) => q830 s x (C (fun (x : ¬p278 s) => q577 s (q78 s h7) x a3)))
  let h9 := fun (x : p259 s) => q1175 s x a1 a4 a2 a3 (fun (x : p254 s) => q1178 s x a1 a4 a2 a3) (q535 s (q231 s h8))
  let h10 := q405 s (q181 s h4) (q766 s (fun (x : p1021 s) => q160 s x h6))
  let h11 := q1166 s h9 (C (q888 s (fun (x : p1154 s) => q294 s x h0)))
  q636 s (q98 s h3) h10 (C (q707 s h11))
private theorem q1192 (s : Local) : ¬p47 s → p39 s → p286 s → ¬p16 s → False := fun a0 a1 a2 a3 =>
  let h0 := C (fun (x : ¬p1045 s) => q1188 s x a2 a3)
  let h1 := fun (x : p192 s) => q1191 s x a0 a3 a2 a1
  let h2 := q668 s (fun (x : p354 s) => q111 s x h0) a3
  let h3 := C (q884 s (fun (x : p1054 s) => q288 s x (C (fun (x : ¬p945 s) => q669 s x h1))))
  let h4 := C (q885 s (fun (x : p884 s) => q290 s x (C (fun (x : ¬p948 s) => q886 s x h1))))
  let h5 := C (fun (x : ¬p443 s) => q392 s x (q429 s (fun (x : p454 s) => q184 s x h0) a0) a1)
  let h6 := q891 s (fun (x : p1254 s) => q296 s x h0) (fun (x : p287 s) => q1185 s x a0 a3)
  let h7 := C (fun (x : ¬p448 s) => q956 s x (q35 s (C (fun (x : ¬p348 s) => q444 s x h2))))
  let h8 := C (fun (x : ¬p353 s) => q627 s x a3 (C (q388 s (fun (x : p334 s) => q19 s x h5))))
  let h9 := q181 s (C (q1160 s h6 (fun (x : p554 s) => q234 s x h0)))
  let h10 := q99 s (C (q1156 s h6 (q170 s h5)))
  let h11 := fun (x : p641 s) => q1034 s h2 h4 (C (fun (x : ¬p1145 s) => q1005 s x (fun (x : p1154 s) => q294 s x h0))) h7 x h5
  let h12 := C (fun (x : ¬p215 s) => q405 s h9 x (C (fun (x : ¬p220 s) => q636 s (q98 s h8) x h3)))
  let h13 := C (q343 s (q142 s (C (fun (x : ¬p1021 s) => q766 s x h12))))
  q927 s h11 (q608 s (fun (x : p654 s) => q263 s x h0) (q639 s h10)) h13
private theorem q1193 (s : Local) : p47 s → ¬p16 s → False := fun a0 a1 =>
  let h0 := fun (x : p353 s) => q101 s x (C (fun (x : ¬p1235 s) => q646 s x (C (fun (x : ¬p287 s) => q1184 s a0 x a1))))
  let h1 := q461 s (fun (x : p357 s) => q41 s x (C (fun (x : ¬p475 s) => q464 s x a0))) a1
  let h2 := q453 s (fun (x : p356 s) => q39 s x (C (fun (x : ¬p465 s) => q458 s x a0))) a1
  let h3 := C (fun (x : ¬p367 s) => q475 s x h2)
  let h4 := q963 s (q53 s (C (fun (x : ¬p379 s) => q504 s x h1)))
  q479 s (q45 s h3) h4 (C (fun (x : ¬p49 s) => q1158 s x (q116 s h3) h0))
private theorem q1194 (s : Local) : p287 s → ¬p16 s → False := q1193 (mirror (rotate s 1))
private theorem q1195 (s : Local) : p286 s → ¬p16 s → False := fun a0 a1 =>
  let h0 := fun (x : p47 s) => q1193 s x a1
  let h1 := C (fun (x : ¬p1045 s) => q1188 s x a0 a1)
  let h2 := C (fun (x : ¬p346 s) => q433 s x (q668 s (fun (x : p354 s) => q111 s x h1) a1))
  let h3 := q144 s (C (fun (x : ¬p432 s) => q347 s x (fun (x : p39 s) => q1192 s h0 x a0 a1)))
  let h4 := fun (x : p353 s) => q101 s x (C (fun (x : ¬p1235 s) => q645 s x (q542 s h3) a0))
  let h5 := q19 s (C (fun (x : ¬p334 s) => q388 s x (q627 s h4 a1)))
  let h6 := C (q391 s h5)
  let h7 := C (fun (x : ¬p665 s) => q1189 s x (C (fun (x : ¬p46 s) => q428 s (fun (x : p454 s) => q184 s x h1) x h6)) a1)
  q782 s (fun (x : p456 s) => q174 s x h7) h0 (C (fun (x : ¬p49 s) => q435 s (q31 s h2) x h6))
private theorem q1196 (s : Local) : p46 s → ¬p16 s → False := q1195 (mirror (rotate s 1))
private theorem q1197 (s : Local) : p1045 s → ¬p16 s → False := fun a0 a1 =>
  let h0 := fun (x : p1254 s) => q296 s x a0
  let h1 := q668 s (fun (x : p354 s) => q111 s x a0) a1
  let h2 := q428 s (fun (x : p454 s) => q184 s x a0) (fun (x : p46 s) => q1196 s x a1)
  let h3 := C (fun (x : ¬p341 s) => q425 s x h1)
  let h4 := C (fun (x : ¬p349 s) => q446 s x h1)
  let h5 := C (q1160 s (q891 s h0 (fun (x : p287 s) => q1194 s x a1)) (fun (x : p554 s) => q234 s x a0))
  let h6 := C (fun (x : ¬p1240 s) => q690 s x (q890 s h0 (fun (x : p286 s) => q1195 s x a1)))
  let h7 := C (fun (x : ¬p440 s) => q353 s x h2)
  let h8 := C (q759 s (q1027 s h6 h4 h3 h7 (C (fun (x : ¬p442 s) => q354 s x h2))))
  let h9 := q605 s (q89 s (C (fun (x : ¬p343 s) => q601 s x h1))) (q393 s (q176 s h5))
  let h10 := C (fun (x : ¬p177 s) => q1068 s x (C (fun (x : ¬p88 s) => q563 s (q1020 s h4) x h8)) (C (q447 s (q37 s h4))))
  q928 s (fun (x : p849 s) => q1026 s x (C (fun (x : ¬p1245 s) => q1015 s x h0)) h6 h4 h3 h7) h9 h10
private theorem q1198 (s : Local) : p665 s → ¬p16 s → False := q1197 (mirror (rotate s 1))
private theorem q1199 (s : Local) : ¬p243 s → p85 s → ¬p16 s → False := fun a0 a1 a2 =>
  let h0 := C (fun (x : ¬p1119 s) => q794 s x a0)
  let h1 := C (fun (x : ¬p1115 s) => q465 s x a0)
  let h2 := C (fun (x : ¬p319 s) => q917 s x (q449 s (fun (x : p351 s) => q42 s x h1) a2))
  let h3 := q816 s (fun (x : p1251 s) => q204 s x h1) (fun (x : p286 s) => q1195 s x a2)
  q1174 s a1 (q973 s (fun (x : p591 s) => q167 s x h0)) h2 (C (fun (x : ¬p1210 s) => q384 s x h3)) h0 (C (fun (x : ¬p1112 s) => q368 s x a0)) (C (fun (x : ¬p1218 s) => q506 s x h3))
private theorem q1200 (s : Local) : ¬p255 s → p145 s → ¬p184 s → False := q1199 (mirror (rotate s 7))
private theorem q1201 (s : Local) : p75 s → ¬p73 s → ¬p586 s → ¬p665 s → ¬p565 s → ¬p575 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := C (fun (x : ¬p578 s) => q839 s x (C (fun (x : ¬p86 s) => q588 s a2 x (C (fun (x : ¬p79 s) => q567 s a4 x a0)))))
  let h1 := q224 s (C (fun (x : ¬p567 s) => q835 s x (q589 s a2) (C (fun (x : ¬p82 s) => q571 s a5 x a0))))
  let h2 := C (fun (x : ¬p109 s) => q633 s a3 x (C (q607 s (q1173 s a0 a1))))
  q660 s (q228 s h0) (C (fun (x : ¬p113 s) => q651 s h1 x h2))
private theorem q1202 (s : Local) : ¬p75 s → p752 s → p1257 s → p1059 s → p1252 s → False := fun a0 a1 a2 a3 a4 =>
  q338 s a3 a2 a4 (C (fun (x : ¬p559 s) => q833 s x a0)) (C (fun (x : ¬p554 s) => q548 s x a0)) a1
private theorem q1203 (s : Local) : p188 s → p1152 s → ¬p196 s → p1156 s → ¬p586 s → p1257 s → p1059 s → ¬p136 s → ¬p286 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
  let h0 := fun (x : p565 s) => q248 s x a3
  let h1 := C (q517 s (q215 s (C (fun (x : ¬p932 s) => q823 s x a0))))
  let h2 := C (fun (x : ¬p752 s) => q934 s x a7 h1)
  let h3 := C (q772 s (fun (x : p1221 s) => q163 s x (C (fun (x : ¬p912 s) => q358 s x a0))))
  let h4 := C (fun (x : ¬p75 s) => q1202 s x h2 a5 a6 (C (fun (x : ¬p1252 s) => q854 s x a8 h3)))
  let h5 := C (fun (x : ¬p578 s) => q839 s x (C (fun (x : ¬p86 s) => q588 s a4 x (C (fun (x : ¬p79 s) => q567 s h0 x h4)))))
  let h6 := q569 s h0
  let h7 := C (fun (x : ¬p558 s) => q832 s x h6 (C (fun (x : ¬p85 s) => q587 s a4 x (C (q566 s h0)))))
  let h8 := C (fun (x : ¬p554 s) => q550 s x h6 (C (fun (x : ¬p73 s) => q1201 s h4 x a4 (fun (x : p665 s) => q276 s x a3) h0 (fun (x : p575 s) => q251 s x a5))))
  q736 s (q255 s h5) (q936 s (fun (x : p958 s) => q333 s x a3 a1 h7 h8 h2) a2)
private theorem q1204 (s : Local) : ¬p554 s → ¬p665 s → ¬p586 s → ¬p565 s → ¬p575 s → False := fun a0 a1 a2 a3 a4 =>
  q550 s a0 (q569 s a3) (C (fun (x : ¬p73 s) => q1201 s (C (q548 s a0)) x a2 a1 a3 a4))
private theorem q1205 (s : Local) : ¬p255 s → ¬p16 s → ¬p786 s → ¬p586 s → ¬p196 s → ¬p945 s → ¬p224 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (fun (x : ¬p1156 s) => q711 s x a0)
  let h1 := C (fun (x : ¬p1157 s) => q720 s x a0)
  let h2 := fun (x : p286 s) => q1195 s x a1
  let h3 := C (fun (x : ¬p1151 s) => q811 s x a0)
  let h4 := C (fun (x : ¬p1152 s) => q850 s x a0)
  let h5 := fun (x : p765 s) => q289 s x h0
  let h6 := C (fun (x : ¬p1059 s) => q999 s x (fun (x : p1095 s) => q307 s x (C (fun (x : ¬p1159 s) => q907 s x a0))))
  let h7 := q673 s h5 (q699 s a2)
  let h8 := C (q1200 s a0 (C (fun (x : ¬p145 s) => q698 s a2 x (C (q672 s h5)))))
  let h9 := C (fun (x : ¬p458 s) => q784 s x (fun (x : p46 s) => q1196 s x a1) (C (fun (x : ¬p54 s) => q1139 s x (q196 s h3) a1 h2)))
  let h10 := fun (x : p445 s) => q146 s x (C (fun (x : ¬p554 s) => q1204 s x (fun (x : p665 s) => q1198 s x a1) a3 (fun (x : p565 s) => q248 s x h0) (fun (x : p575 s) => q249 s x h1)))
  let h11 := fun (x : p188 s) => q1203 s x h4 a4 h0 a3 (C (fun (x : ¬p1257 s) => q1018 s x (fun (x : p1275 s) => q308 s x h1))) h6 h7 h2
  let h12 := C (q350 s (q148 s (C (fun (x : ¬p921 s) => q762 s x h11 h8))))
  q332 s (C (fun (x : ¬p958 s) => q1038 s x a6 (q250 s h4) h11 a5)) h0 h3 h9 (C (q955 s h10)) (C (fun (x : ¬p751 s) => q932 s x h7 h12))
private theorem q1206 (s : Local) : ¬p565 s → ¬p554 s → p190 s → ¬p16 s → False := fun a0 a1 a2 a3 =>
  let h0 := fun (x : p665 s) => q1198 s x a3
  let h1 := C (q607 s (q214 s (C (fun (x : ¬p545 s) => q967 s x a1))))
  let h2 := q161 s (C (q1153 s a3 (fun (x : p1045 s) => q1197 s x a3)))
  let h3 := C (q1204 s a1 h0 h2 a0)
  let h4 := C (fun (x : ¬p86 s) => q588 s h2 x (C (fun (x : ¬p79 s) => q567 s a0 x (C (q548 s a1)))))
  let h5 := q461 s (fun (x : p357 s) => q76 s x h3) a3
  let h6 := q660 s (q228 s (C (fun (x : ¬p578 s) => q839 s x h4)))
  let h7 := C (fun (x : ¬p1270 s) => q757 s x (q724 s (q251 s h3) (fun (x : p286 s) => q1195 s x a3)))
  q1031 s (q783 s (fun (x : p457 s) => q156 s x h3) (fun (x : p46 s) => q1196 s x a3)) (C (q2 s a2)) (C (fun (x : ¬p676 s) => q651 s x h6 (C (fun (x : ¬p109 s) => q633 s h0 x h1)))) (C (fun (x : ¬p373 s) => q658 s x h5)) (C (q1001 s (q134 s h7))) (C (fun (x : ¬p378 s) => q494 s x h5))
private theorem q1207 (s : Local) : ¬p676 s → ¬p665 s → p223 s → ¬p49 s → False := q1206 (rotate s 1)
private theorem q1208 (s : Local) : p565 s → ¬p1045 s → ¬p16 s → False := fun a0 a1 a2 =>
  let h0 := C (fun (x : ¬p367 s) => q475 s x (q453 s (fun (x : p356 s) => q74 s x a0) a2))
  let h1 := C (fun (x : ¬p223 s) => q676 s a1 x (C (q707 s (q247 s a0))))
  q1207 s (q102 s h0) (fun (x : p665 s) => q1198 s x a2) h1 (q782 s (fun (x : p456 s) => q154 s x a0) (fun (x : p47 s) => q1193 s x a2))
private theorem q1209 (s : Local) : p1145 s → ¬p665 s → ¬p16 s → False := q1208 (mirror (rotate s 1))
private theorem q1210 (s : Local) : ¬p188 s → ¬p16 s → p253 s → p190 s → False := fun a0 a1 a2 a3 =>
  let h0 := q246 s (C (q1157 s a1 (fun (x : p665 s) => q1198 s x a1)))
  let h1 := q828 s (fun (x : p1132 s) => q226 s x (C (fun (x : ¬p923 s) => q526 s x a0 a3)))
  q558 s h0 h1 a2
private theorem q1211 (s : Local) : ¬p225 s → p752 s → p554 s → p558 s → p1152 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (fun (x : ¬p958 s) => q1148 s x (fun (x : p985 s) => q302 s x (C (fun (x : ¬p1058 s) => q896 s x a0))))
  let h1 := C (q1066 s (fun (x : p1165 s) => q303 s x (C (fun (x : ¬p1056 s) => q707 s x a0))))
  q333 s h0 h1 a4 a3 a2 a1
private theorem q1212 (s : Local) : ¬p1125 s → ¬p254 s → ¬p1015 s → p554 s → p558 s → ¬p136 s → p255 s → ¬p16 s → p190 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
  let h0 := C (fun (x : ¬p188 s) => q1210 s x a7 (C (fun (x : ¬p253 s) => q681 s (q236 s a3) x a6)) a8)
  let h1 := q532 s (fun (x : p1020 s) => q80 s x (C (fun (x : ¬p902 s) => q583 s x h0)))
  let h2 := C (q517 s (q215 s (C (fun (x : ¬p932 s) => q823 s x h0))))
  let h3 := C (fun (x : ¬p225 s) => q1211 s x (C (fun (x : ¬p752 s) => q934 s x a5 h2)) a3 a4 (C (fun (x : ¬p1152 s) => q852 s x (q574 s a0) (C (fun (x : ¬p247 s) => q572 s a0 x a6)))))
  let h4 := fun (x : p1210 s) => q54 s x (C (fun (x : ¬p1001 s) => q500 s x h1 (C (fun (x : ¬p214 s) => q460 s a2 x h3))))
  let h5 := q766 s (fun (x : p1021 s) => q160 s x (C (fun (x : ¬p912 s) => q358 s x h0)))
  let h6 := C (fun (x : ¬p1014 s) => q439 s x h5 (C (fun (x : ¬p223 s) => q676 s (q234 s a3) x h3)))
  let h7 := C (fun (x : ¬p1115 s) => q466 s x (q807 s (fun (x : p1141 s) => q191 s x h6) a1) a6)
  q204 s (C (fun (x : ¬p1251 s) => q816 s x (fun (x : p286 s) => q1195 s x a7) (C (q384 s h4)))) h7
private theorem q1213 (s : Local) : p1035 s → ¬p257 s → ¬p16 s → ¬p76 s → False := fun a0 a1 a2 a3 =>
  let h0 := C (fun (x : ¬p531 s) => q923 s x (q524 s (fun (x : p553 s) => q221 s x a0) a3))
  let h1 := q398 s (fun (x : p453 s) => q175 s x a0) (fun (x : p46 s) => q1196 s x a2)
  q1110 s (q627 s (fun (x : p353 s) => q98 s x a0) a2) (q878 s (fun (x : p1153 s) => q279 s x a0) a1) (C (fun (x : ¬p430 s) => q345 s x h1)) (C (fun (x : ¬p432 s) => q347 s x h1)) h0
private theorem q1214 (s : Local) : p453 s → ¬p11 s → ¬p250 s → ¬p190 s → False := q1213 (mirror (rotate s 9))
private theorem q1215 (s : Local) : ¬p276 s → p354 s → ¬p16 s → False := fun a0 a1 a2 =>
  q1014 s (C (q1157 s a2 (fun (x : p665 s) => q1198 s x a2))) (C (q687 s (q115 s a1))) a0
private theorem q1216 (s : Local) : ¬p1135 s → p255 s → p554 s → ¬p190 s → ¬p16 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (fun (x : ¬p934 s) => q610 s x a3 (C (q669 s (q232 s a2))))
  let h1 := q246 s (C (q1157 s a4 (fun (x : p665 s) => q1198 s x a4)))
  q864 s (fun (x : p1143 s) => q268 s x h0) (q559 s h1) (C (fun (x : ¬p250 s) => q641 s a0 x a1))
private theorem q1217 (s : Local) : ¬p190 s → p192 s → p39 s → ¬p16 s → False := fun a0 a1 a2 a3 =>
  let h0 := C (fun (x : ¬p934 s) => q610 s x a0 a1)
  let h1 := q246 s (C (q1157 s a3 (fun (x : p665 s) => q1198 s x a3)))
  let h2 := C (fun (x : ¬p250 s) => q1214 s (C (fun (x : ¬p453 s) => q398 s x (fun (x : p46 s) => q1196 s x a3) a2)) (q603 s (fun (x : p343 s) => q91 s x h0)) x a0)
  q864 s (fun (x : p1143 s) => q268 s x h0) (q559 s h1) h2
private theorem q1218 (s : Local) : ¬p9 s → p190 s → False := fun a0 a1 =>
  let h0 := C (fun (x : ¬p188 s) => q526 s (q63 s (C (fun (x : ¬p332 s) => q514 s x a0))) x a1)
  let h1 := q769 s (fun (x : p1121 s) => q162 s x (C (fun (x : ¬p912 s) => q358 s x h0)))
  let h2 := C (fun (x : ¬p250 s) => q1159 s x (q19 s (C (fun (x : ¬p334 s) => q388 s x a0))) (fun (x : p1020 s) => q80 s x (C (fun (x : ¬p902 s) => q583 s x h0))))
  q411 s (q24 s (C (fun (x : ¬p331 s) => q385 s x a0))) h1 h2
private theorem q1219 (s : Local) : ¬p1152 s → ¬p16 s → ¬p257 s → False := fun a0 a1 a2 =>
  let h0 := fun (x : p665 s) => q1198 s x a1
  q1004 s (q246 s (C (q1157 s a1 h0))) (q852 s a0 a2) (C (q680 s (fun (x : p1145 s) => q1209 s x h0 a1)))
private theorem q1220 (s : Local) : ¬p558 s → ¬p16 s → ¬p77 s → False := q1219 (mirror (rotate s 1))
private theorem q1221 (s : Local) : p912 s → p244 s → p220 s → ¬p281 s → p273 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (fun (x : ¬p1232 s) => q829 s x a3 (C (fun (x : ¬p277 s) => q773 s (fun (x : p1221 s) => q163 s x a0) x a4)))
  let h1 := C (fun (x : ¬p1013 s) => q405 s x (q766 s (fun (x : p1021 s) => q160 s x a0)) a2)
  q535 s (q231 s h0) (C (fun (x : ¬p251 s) => q801 s (fun (x : p1131 s) => q181 s x h1) x a1))
private theorem q1222 (s : Local) : p576 s → p22 s → p46 s → ¬p287 s → p291 s → False := q1221 (mirror (rotate s 9))
private theorem q1223 (s : Local) : p255 s → p243 s → p554 s → ¬p16 s → p190 s → ¬p765 s → p558 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := q189 s (C (q1153 s a3 (q234 s a2)))
  let h1 := C (fun (x : ¬p276 s) => q1215 s x (C (q946 s (fun (x : p345 s) => q68 s x a2))) a3)
  let h2 := q246 s (C (q1157 s a3 (fun (x : p665 s) => q1198 s x a3)))
  let h3 := q559 s h2
  let h4 := q253 s (C (fun (x : ¬p1252 s) => q854 s x (fun (x : p286 s) => q1195 s x a3) h1))
  let h5 := C (fun (x : ¬p1151 s) => q812 s x (q682 s (q236 s a2) h3) a1)
  q1212 s h4 h3 (q200 s h5) a2 a6 (q673 s a5 (q699 s h0)) a0 a3 a4
private theorem q1224 (s : Local) : p255 s → ¬p16 s → p190 s → ¬p586 s → ¬p565 s → p554 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := C (fun (x : ¬p243 s) => q1199 s x (C (fun (x : ¬p85 s) => q587 s a3 x (C (q566 s a4)))) a1)
  q1223 s a0 h0 a5 a1 a2 (q233 s (C (fun (x : ¬p556 s) => q968 s x a4))) (C (fun (x : ¬p558 s) => q1220 s x a1 (q569 s a4)))
private theorem q1225 (s : Local) : ¬p16 s → ¬p786 s → ¬p586 s → ¬p945 s → ¬p255 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (q1157 s a0 (fun (x : p665 s) => q1198 s x a0))
  let h1 := q671 s a3 (q553 s (q241 s h0))
  q1205 s a4 a0 a1 a2 h1 a3 (q557 s (q244 s h0))
private theorem q1226 (s : Local) : ¬p565 s → p554 s → ¬p16 s → p192 s → p39 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (q1153 s a2 (q234 s a1))
  let h1 := q161 s h0
  q1225 s a2 (q189 s h0) h1 (q232 s a1) (fun (x : p255 s) => q1224 s x a2 (C (fun (x : ¬p190 s) => q1217 s x a3 a4 a2)) h1 a0 a1)
private theorem q1227 (s : Local) : p565 s → ¬p1045 s → ¬p16 s → False := fun a0 a1 a2 =>
  q1208 s a0 a1 a2
private theorem q1228 (s : Local) : p565 s → ¬p16 s → False := fun a0 a1 =>
  q1227 s a0 (fun (x : p1045 s) => q1197 s x a1) a1
private theorem q1229 (s : Local) : p1145 s → ¬p16 s → False := q1228 (mirror (rotate s 1))
private theorem q1230 (s : Local) : ¬p554 s → p39 s → ¬p16 s → False := fun a0 a1 a2 =>
  let h0 := fun (x : p192 s) => q1217 s (fun (x : p190 s) => q1206 s (fun (x : p565 s) => q1228 s x a2) a0 x a2) x a1 a2
  let h1 := q291 s (C (q1005 s (fun (x : p1145 s) => q1229 s x a2)))
  q669 s h1 h0
private theorem q1231 (s : Local) : p39 s → ¬p16 s → False := fun a0 a1 =>
  let h0 := C (fun (x : ¬p554 s) => q1230 s x a0 a1)
  q669 s (q232 s h0) (fun (x : p192 s) => q1226 s (fun (x : p565 s) => q1228 s x a1) h0 a1 x a0)
private theorem q1232 (s : Local) : p273 s → ¬p250 s → False := q1231 (rotate s 8)
private theorem q1233 (s : Local) : p291 s → ¬p16 s → False := q1231 (mirror (rotate s 1))
private theorem q1234 (s : Local) : p554 s → ¬p16 s → False := fun a0 a1 =>
  let h0 := q161 s (C (q1153 s a1 (q234 s a0)))
  let h1 := q308 s (C (fun (x : ¬p1275 s) => q909 s x (fun (x : p291 s) => q1233 s x a1)))
  let h2 := q246 s (C (q1157 s a1 (fun (x : p665 s) => q1198 s x a1)))
  let h3 := C (q720 s h1)
  let h4 := fun (x : p190 s) => q1224 s h3 a1 x h0 (fun (x : p565 s) => q1228 s x a1) a0
  let h5 := C (fun (x : ¬p934 s) => q610 s x h4 (C (q669 s (q232 s a0))))
  let h6 := q627 s (fun (x : p353 s) => q100 s x (C (fun (x : ¬p1135 s) => q1216 s x h3 a0 h4 a1))) a1
  let h7 := fun (x : p273 s) => q1232 s x (q864 s (fun (x : p1143 s) => q268 s x h5) (q559 s h2))
  q418 s (q27 s (C (fun (x : ¬p331 s) => q385 s x h6))) h7
private theorem q1235 (s : Local) : p1156 s → ¬p16 s → False := q1234 (mirror (rotate s 1))
private theorem q1236 (s : Local) : ¬p16 s → False := fun a0 =>
  let h0 := q246 s (C (q1157 s a0 (fun (x : p665 s) => q1198 s x a0)))
  let h1 := q311 s (C (fun (x : ¬p1276 s) => q913 s x (fun (x : p291 s) => q1233 s x a0)))
  q712 s (fun (x : p1156 s) => q1235 s x a0) (q682 s (fun (x : p1145 s) => q1229 s x a0) (q559 s h0)) (C (q734 s h1))
private theorem q1237 (s : Local) : ¬p49 s → False := q1236 (rotate s 1)
private theorem q1238 (s : Local) : ¬p82 s → False := q1236 (rotate s 2)
private theorem q1239 (s : Local) : ¬p115 s → False := q1236 (rotate s 3)
private theorem q1240 (s : Local) : ¬p148 s → False := q1236 (rotate s 4)
private theorem q1241 (s : Local) : ¬p184 s → False := q1236 (rotate s 6)
private theorem q1242 (s : Local) : ¬p217 s → False := q1236 (rotate s 7)
private theorem q1243 (s : Local) : ¬p250 s → False := q1236 (rotate s 8)
private theorem q1244 (s : Local) : ¬p283 s → False := q1236 (rotate s 9)
private theorem q1245 (s : Local) : ¬p39 s → p334 s → p286 s → ¬p1145 s → p225 s → ¬p76 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := C (q1243 s )
  let h1 := C (fun (x : ¬p432 s) => q347 s x a0)
  let h2 := C (fun (x : ¬p554 s) => q549 s x a5 (C (q520 s (q60 s a1))))
  let h3 := C (q669 s (q291 s (C (q1005 s a3))))
  let h4 := q267 s (C (fun (x : ¬p1043 s) => q1115 s h0 x a4 (q683 s a3) (q143 s h1)))
  let h5 := fun (x : p7 s) => q1162 s h2 x a2 (q530 s (q141 s h1)) h0 a4
  q1218 s (fun (x : p9 s) => q1169 s h5 x h1) (C (fun (x : ¬p190 s) => q610 s h4 x h3))
private theorem q1246 (s : Local) : ¬p258 s → p79 s → ¬p292 s → False := fun a0 a1 a2 =>
  let h0 := C (fun (x : ¬p1167 s) => q734 s x a0)
  let h1 := fun (x : p486 s) => q208 s x (C (fun (x : ¬p1268 s) => q747 s x (fun (x : p288 s) => q1167 s a2 x h0)))
  let h2 := C (fun (x : ¬p587 s) => q592 s x (C (fun (x : ¬p83 s) => q581 s (fun (x : p576 s) => q254 s x h0) x a1)))
  q792 s (fun (x : p478 s) => q164 s x h2) (C (fun (x : ¬p56 s) => q490 s h1 x (C (q1237 s ))))
private theorem q1247 (s : Local) : ¬p6 s → p187 s → ¬p274 s → False := q1246 (mirror (rotate s 9))
private theorem q1248 (s : Local) : ¬p243 s → ¬p289 s → ¬p10 s → False := fun a0 a1 a2 =>
  let h0 := C (fun (x : ¬p1119 s) => q794 s x a0)
  let h1 := q818 s (fun (x : p1261 s) => q210 s x (C (fun (x : ¬p1116 s) => q483 s x a0))) a1
  let h2 := q386 s (fun (x : p331 s) => q24 s x (C (fun (x : ¬p1113 s) => q409 s x a0))) a2
  let h3 := C (fun (x : ¬p518 s) => q966 s x (fun (x : p581 s) => q1040 s x (C (q1239 s )) (fun (x : p791 s) => q1024 s x h0)))
  q314 s h3 (C (fun (x : ¬p1112 s) => q368 s x a0)) h0 (C (fun (x : ¬p1218 s) => q506 s x h1)) (C (fun (x : ¬p1210 s) => q384 s x h1)) (C (fun (x : ¬p319 s) => q917 s x h2))
private theorem q1249 (s : Local) : ¬p273 s → p338 s → p530 s → p1134 s → p145 s → ¬p10 s → p243 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (q342 s (fun (x : p321 s) => q14 s x (C (fun (x : ¬p1212 s) => q376 s x a0))))
  let h1 := C (fun (x : ¬p332 s) => q515 s x a5 h0)
  let h2 := C (fun (x : ¬p738 s) => q926 s x (q519 s (q59 s h1)) a4)
  let h3 := C (fun (x : ¬p1130 s) => q620 s x (q535 s (q65 s h1)) (C (fun (x : ¬p241 s) => q1172 s x a6 (C (fun (x : ¬p1210 s) => q384 s x a0)))))
  q323 s h2 a3 h3 a1 h1 a2
private theorem q1250 (s : Local) : p288 s → p9 s → p1271 s → p971 s → ¬p289 s → p46 s → ¬p23 s → ¬p17 s → ¬p20 s → ¬p259 s → ¬p280 s → ¬p292 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
  let h0 := C (fun (x : ¬p1179 s) => q940 s x (q735 s (q1167 s a11 a0) a9))
  let h1 := C (fun (x : ¬p19 s) => q647 s (fun (x : p363 s) => q104 s x (C (fun (x : ¬p1236 s) => q656 s x a10 a0))) x a1)
  let h2 := C (fun (x : ¬p50 s) => q457 s (q39 s (C (fun (x : ¬p356 s) => q454 s x a7 h1))) x a5)
  let h3 := q741 s (q125 s (C (fun (x : ¬p376 s) => q732 s x a6 h1))) a4
  let h4 := C (fun (x : ¬p1278 s) => q752 s x h3)
  let h5 := q487 s (fun (x : p368 s) => q47 s x (C (fun (x : ¬p486 s) => q491 s x h2))) a8
  let h6 := C (q961 s (fun (x : p479 s) => q340 s h0 h4 a2 x (C (fun (x : ¬p476 s) => q480 s x h2)) a3))
  q53 s (C (fun (x : ¬p379 s) => q504 s x (fun (x : p21 s) => q1168 s h5 x h4))) h6
private theorem q1251 (s : Local) : ¬p288 s → p189 s → ¬p221 s → p244 s → ¬p1045 s → p225 s → ¬p257 s → p258 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  let h0 := C (fun (x : ¬p247 s) => q585 s (q259 s (C (fun (x : ¬p1262 s) => q856 s x a0))) x a7)
  let h1 := C (fun (x : ¬p241 s) => q750 s (q130 s (C (fun (x : ¬p1260 s) => q746 s x a0))) x a7)
  let h2 := q279 s (C (fun (x : ¬p1153 s) => q878 s x a6 (C (q1243 s ))))
  q1047 s a5 a3 h1 a1 a2 h2 a4 (q250 s (C (fun (x : ¬p1152 s) => q852 s x a6 h0)))
private theorem q1252 (s : Local) : p190 s → p244 s → p1271 s → ¬p289 s → p46 s → ¬p23 s → ¬p17 s → ¬p20 s → ¬p259 s → ¬p280 s → ¬p292 s → ¬p221 s → ¬p1045 s → p225 s → ¬p257 s → p258 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
  let h0 := C (fun (x : ¬p214 s) => q460 s (q200 s (C (fun (x : ¬p1151 s) => q813 s x a14 a1))) x a13)
  let h1 := fun (x : p971 s) => q1250 s (C (fun (x : ¬p288 s) => q1251 s x (C (q2 s a0)) a11 a1 a12 a13 a14 a15)) (C (fun (x : ¬p9 s) => q1218 s x a0)) a2 x a3 a4 a5 a6 a7 a8 a9 a10
  q400 s (q178 s (C (fun (x : ¬p1031 s) => q798 s x a11 h0))) (q942 s h1) a0
private theorem q1253 (s : Local) : ¬p971 s → ¬p203 s → False := fun a0 a1 =>
  q941 s a0 a1 (C (q1241 s ))
private theorem q1254 (s : Local) : ¬p288 s → ¬p221 s → p258 s → ¬p257 s → p244 s → ¬p1045 s → p225 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  q277 s (C (fun (x : ¬p1153 s) => q878 s x a3 (C (q1243 s )))) (C (fun (x : ¬p935 s) => q629 s x (fun (x : p189 s) => q1251 s a0 x a1 a4 a5 a6 a3 a2)))
private theorem q1255 (s : Local) : ¬p221 s → p258 s → p225 s → p192 s → ¬p257 s → p1271 s → p46 s → ¬p23 s → ¬p17 s → ¬p20 s → ¬p259 s → p244 s → ¬p1045 s → ¬p203 s → ¬p287 s → p256 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
  let h0 := C (q1236 s )
  let h1 := fun (x : p1143 s) => q271 s x (C (fun (x : ¬p1034 s) => q614 s x a0 (C (fun (x : ¬p223 s) => q676 s a12 x a2))))
  let h2 := q725 s (q120 s (C (fun (x : ¬p375 s) => q719 s x a7 h0))) a14
  let h3 := q717 s (q118 s (C (fun (x : ¬p365 s) => q706 s x a9 h0))) a14
  let h4 := fun (x : p1253 s) => q282 s x (C (fun (x : ¬p1135 s) => q642 s x (q865 s h1) a15))
  let h5 := q880 s h4 a14
  let h6 := fun (x : p1043 s) => q267 s x (C (fun (x : ¬p934 s) => q610 s x (fun (x : p190 s) => q1252 s x a11 a5 h3 a6 a7 a8 a9 a10 h5 h2 a0 a12 a2 a4 a1) a3))
  let h7 := C (fun (x : ¬p332 s) => q514 s x (fun (x : p9 s) => q1250 s (C (fun (x : ¬p288 s) => q1254 s x a0 a1 a4 a11 a12 a2)) x a5 (C (fun (x : ¬p971 s) => q1253 s x a13)) h3 a6 a7 a8 a9 a10 h5 h2))
  q65 s h7 (C (q1115 s (C (q1243 s )) h6 a2 a4))
private theorem q1256 (s : Local) : ¬p586 s → p192 s → ¬p10 s → p225 s → p1134 s → p530 s → ¬p257 s → p46 s → ¬p23 s → ¬p17 s → ¬p20 s → ¬p259 s → ¬p1045 s → p138 s → ¬p287 s → p256 s → p79 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 =>
  let h0 := C (fun (x : ¬p86 s) => q588 s a0 x a16)
  let h1 := C (q1236 s )
  let h2 := C (fun (x : ¬p145 s) => q698 s (q239 s (C (fun (x : ¬p568 s) => q971 s x a0))) x a13)
  let h3 := q737 s (q255 s (C (fun (x : ¬p578 s) => q839 s x h0)))
  let h4 := q717 s (q118 s (C (fun (x : ¬p365 s) => q706 s x a10 h1))) a14
  let h5 := q725 s (q120 s (C (fun (x : ¬p375 s) => q719 s x a8 h1))) a14
  let h6 := C (q508 s (fun (x : p389 s) => q87 s x (C (fun (x : ¬p598 s) => q599 s x h0))))
  let h7 := C (fun (x : ¬p258 s) => q1246 s x a16 h5)
  let h8 := C (fun (x : ¬p273 s) => q1249 s x (C (fun (x : ¬p338 s) => q415 s x a2 h6)) a5 a4 h2 a2 (C (fun (x : ¬p243 s) => q1248 s x h4 a2)))
  let h9 := C (fun (x : ¬p244 s) => q484 s (q210 s (C (fun (x : ¬p1261 s) => q818 s x h4 h8))) x h7)
  let h10 := C (fun (x : ¬p221 s) => q1255 s x h7 a3 a1 a6 (C (fun (x : ¬p1271 s) => q820 s x h5 h8)) a7 a8 a9 a10 a11 h9 a12 h3 a14 a15)
  let h11 := fun (x : p1231 s) => q182 s x (C (fun (x : ¬p1013 s) => q406 s x h10))
  let h12 := q515 s (fun (x : p332 s) => q64 s x (C (fun (x : ¬p1023 s) => q530 s x h10))) a2
  let h13 := q804 s h11 (q868 s (fun (x : p1243 s) => q273 s x a4))
  let h14 := q282 s (C (fun (x : ¬p1253 s) => q880 s x a14 (C (fun (x : ¬p280 s) => q803 s h11 x h8))))
  let h15 := q271 s (C (fun (x : ¬p1143 s) => q865 s x (C (fun (x : ¬p251 s) => q642 s h14 x a15))))
  let h16 := q238 s (C (fun (x : ¬p1042 s) => q844 s x (q615 s h15) (C (q1242 s ))))
  q1247 s h12 (C (fun (x : ¬p187 s) => q551 s h16 x a1)) h13
private theorem q1257 (s : Local) : p9 s → ¬p280 s → p288 s → ¬p289 s → p46 s → ¬p23 s → ¬p17 s → ¬p20 s → ¬p259 s → ¬p292 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
  let h0 := C (fun (x : ¬p19 s) => q647 s (fun (x : p363 s) => q104 s x (C (fun (x : ¬p1236 s) => q656 s x a1 a2))) x a0)
  let h1 := q741 s (q125 s (C (fun (x : ¬p376 s) => q732 s x a5 h0))) a3
  let h2 := q737 s (fun (x : p987 s) => q309 s x (C (fun (x : ¬p1278 s) => q752 s x h1)))
  q1253 s (fun (x : p971 s) => q1250 s a2 a0 (C (fun (x : ¬p1271 s) => q819 s x h1)) x a3 a4 a5 a6 a7 a8 a1 a9) h2
private theorem q1258 (s : Local) : ¬p9 s → ¬p289 s → ¬p468 s → p39 s → False := fun a0 a1 a2 a3 =>
  let h0 := C (fun (x : ¬p55 s) => q417 s (q26 s (C (fun (x : ¬p338 s) => q414 s x a0))) x a3)
  let h1 := q206 s (C (fun (x : ¬p476 s) => q480 s x (C (fun (x : ¬p50 s) => q789 s a2 x h0))))
  let h2 := C (fun (x : ¬p52 s) => q408 s (q23 s (C (fun (x : ¬p337 s) => q407 s x a0))) x a3)
  let h3 := q211 s (C (fun (x : ¬p487 s) => q498 s x (q790 s a2) h2))
  q741 s h1 a1 (C (q752 s h3))
private theorem q1259 (s : Local) : p286 s → ¬p76 s → p192 s → ¬p17 s → ¬p1045 s → ¬p1145 s → ¬p445 s → p334 s → ¬p565 s → ¬p290 s → ¬p1245 s → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
  let h0 := q689 s a10
  let h1 := C (fun (x : ¬p1265 s) => q905 s x a9 a0)
  let h2 := C (q1236 s )
  let h3 := q683 s a5
  let h4 := q306 s h1
  let h5 := C (q707 s (q305 s h1))
  let h6 := fun (x : p343 s) => q94 s x (C (fun (x : ¬p1234 s) => q623 s x (C (fun (x : ¬p284 s) => q688 s a10 x a0))))
  let h7 := C (q672 s (q233 s (C (fun (x : ¬p556 s) => q968 s x a8))))
  let h8 := C (fun (x : ¬p39 s) => q1245 s x a7 a0 a5 h5 a1)
  let h9 := q603 s h6
  let h10 := q713 s h4 h3
  let h11 := C (fun (x : ¬p335 s) => q396 s x h9 h2)
  let h12 := q62 s h11
  let h13 := C (fun (x : ¬p79 s) => q567 s a8 x (C (q523 s h12)))
  let h14 := C (q1114 s h2 a6 h8 h9)
  let h15 := fun (x : p20 s) => q948 s h14 x a3
  let h16 := C (fun (x : ¬p46 s) => q398 s (q20 s h11) x h8)
  let h17 := q717 s (q118 s h14) h0
  let h18 := fun (x : p347 s) => q33 s x (C (fun (x : ¬p474 s) => q441 s x (C (fun (x : ¬p44 s) => q778 s a6 x h16))))
  let h19 := q440 s h18
  let h20 := q725 s (q120 s (C (fun (x : ¬p375 s) => q719 s x h19 h2))) h0
  let h21 := C (fun (x : ¬p256 s) => q712 s h4 x (C (fun (x : ¬p258 s) => q1246 s x h13 h20)))
  let h22 := C (fun (x : ¬p254 s) => q682 s a5 x h21)
  let h23 := C (fun (x : ¬p1134 s) => q618 s x h22)
  let h24 := q868 s (fun (x : p1243 s) => q273 s x h23)
  let h25 := q849 s (fun (x : p1242 s) => q246 s x (C (fun (x : ¬p1124 s) => q559 s x h22)))
  let h26 := q628 s (fun (x : p353 s) => q101 s x (C (fun (x : ¬p1235 s) => q645 s x h24 a0))) a3
  let h27 := C (fun (x : ¬p586 s) => q1256 s x a2 h26 h5 h23 (C (fun (x : ¬p530 s) => q922 s x (q524 s h12 a1))) h3 h16 h19 a3 h15 h10 a4 h7 h0 h21 h13)
  let h28 := C (fun (x : ¬p280 s) => q1257 s (C (fun (x : ¬p9 s) => q1258 s x h17 (fun (x : p468 s) => q161 s x h27) h8)) x (C (q747 s (q258 s h27))) h17 h16 h19 a3 h15 h10 h20)
  let h29 := C (fun (x : ¬p251 s) => q642 s (q282 s (C (fun (x : ¬p1253 s) => q880 s x h0 h28))) x h21)
  let h30 := q615 s (q271 s (C (fun (x : ¬p1143 s) => q865 s x h29)))
  let h31 := q238 s (C (fun (x : ¬p1042 s) => q844 s x h30 (C (q1242 s ))))
  let h32 := q804 s (fun (x : p1231 s) => q183 s x (C (fun (x : ¬p1113 s) => q412 s x h29))) h24
  let h33 := q515 s (fun (x : p332 s) => q66 s x (C (fun (x : ¬p1223 s) => q541 s x h25 h28))) h26
  q1247 s h33 (C (fun (x : ¬p187 s) => q551 s h31 x a2)) h32
private theorem q1260 (s : Local) : ¬p39 s → p554 s → ¬p286 s → ¬p787 s → ¬p83 s → ¬p565 s → ¬p76 s → False := fun a0 a1 a2 a3 a4 a5 a6 =>
  let h0 := C (fun (x : ¬p432 s) => q347 s x a0)
  let h1 := q704 s a3
  let h2 := C (q543 s (q145 s (C (fun (x : ¬p439 s) => q770 s x a0))))
  let h3 := C (q523 s (q139 s (C (fun (x : ¬p435 s) => q761 s x a0))))
  let h4 := q235 s (C (fun (x : ¬p557 s) => q831 s x (fun (x : p77 s) => q1 s x a6) (C (q1238 s ))))
  let h5 := q1025 s (C (fun (x : ¬p779 s) => q982 s x h1 (C (q1240 s ))))
  let h6 := C (fun (x : ¬p1252 s) => q854 s x a2 (C (q539 s (q144 s h0))))
  let h7 := C (fun (x : ¬p1153 s) => q878 s x (q683 s (q236 s a1)) (C (q1243 s )))
  let h8 := q256 s (C (fun (x : ¬p576 s) => q581 s x a4 (C (fun (x : ¬p79 s) => q567 s a5 x h3))))
  let h9 := q631 s (q277 s h7) (q527 s (q140 s h0))
  let h10 := C (fun (x : ¬p752 s) => q934 s x (q679 s h4 h1) (C (q517 s (q135 s h0))))
  q335 s (C (fun (x : ¬p959 s) => q938 s x h9 (C (q745 s h5)))) (C (fun (x : ¬p1256 s) => q716 s x a2 (C (q740 s h8)))) h6 (C (fun (x : ¬p559 s) => q834 s x a6 h2)) a1 h10
private theorem q1261 (s : Local) : p343 s → p285 s → p258 s → ¬p1246 s → ¬p1145 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := q701 s a3 (q623 s (q94 s a0))
  let h1 := q682 s a4 (q618 s (q93 s a0))
  q306 s (C (fun (x : ¬p1265 s) => q904 s x h0 a1)) (C (fun (x : ¬p1156 s) => q712 s x h1 a2))
private theorem q1262 (s : Local) : ¬p1257 s → p258 s → ¬p565 s → ¬p286 s → p554 s → ¬p76 s → False := fun a0 a1 a2 a3 a4 a5 =>
  let h0 := C (q1236 s )
  let h1 := C (fun (x : ¬p1278 s) => q752 s x (q724 s a0 a3))
  let h2 := C (fun (x : ¬p364 s) => q692 s x (C (fun (x : ¬p14 s) => q426 s (fun (x : p345 s) => q68 s x a4) x h0)))
  let h3 := C (fun (x : ¬p476 s) => q479 s x (q499 s (fun (x : p487 s) => q211 s x h1)) (C (q1237 s )))
  let h4 := C (fun (x : ¬p39 s) => q1260 s x a4 a3 (fun (x : p787 s) => q301 s x h1) (q592 s (fun (x : p587 s) => q260 s x h1)) a2 a5)
  let h5 := C (fun (x : ¬p1256 s) => q716 s x a3 (C (q740 s (q206 s h3))))
  let h6 := q603 s (fun (x : p343 s) => q1261 s x (C (q723 s a0)) a1 (q117 s h2) (q236 s a4))
  q1114 s h0 (fun (x : p445 s) => q146 s x a4) h4 h6 (fun (x : p365 s) => q118 s x h5)
private theorem q1263 (s : Local) : p258 s → ¬p286 s → p554 s → ¬p76 s → ¬p565 s → False := fun a0 a1 a2 a3 a4 =>
  let h0 := C (q1236 s )
  let h1 := C (q1237 s )
  let h2 := C (fun (x : ¬p14 s) => q426 s (fun (x : p345 s) => q68 s x a2) x h0)
  let h3 := C (fun (x : ¬p23 s) => q719 s (fun (x : p375 s) => q120 s x (C (fun (x : ¬p1257 s) => q1262 s x a0 a4 a1 a2 a3))) x h0)
  let h4 := C (fun (x : ¬p367 s) => q477 s x h3)
  let h5 := C (q520 s (q60 s (C (fun (x : ¬p334 s) => q390 s x h2))))
  let h6 := q45 s h4
  let h7 := q441 s (q33 s (C (fun (x : ¬p347 s) => q440 s x h3)))
  let h8 := fun (x : p378 s) => q50 s x (C (fun (x : ¬p487 s) => q499 s x (C (fun (x : ¬p53 s) => q479 s h6 x h1))))
  let h9 := q121 s (C (fun (x : ¬p385 s) => q727 s x (q497 s h8) h0))
  let h10 := C (fun (x : ¬p79 s) => q554 s (q147 s (C (fun (x : ¬p446 s) => q779 s x h7 h1))) x h5)
  let h11 := fun (x : p343 s) => q1261 s x (C (q728 s h9)) a0 (q117 s (C (fun (x : ¬p364 s) => q692 s x h2))) (q236 s a2)
  let h12 := C (fun (x : ¬p587 s) => q592 s x (C (fun (x : ¬p83 s) => q581 s (q79 s h4) x h10)))
  let h13 := q20 s (C (fun (x : ¬p335 s) => q396 s x (q603 s h11) h0))
  let h14 := C (fun (x : ¬p486 s) => q490 s x (q792 s (fun (x : p478 s) => q164 s x h12)) h1)
  let h15 := C (fun (x : ¬p1256 s) => q716 s x a1 (C (q747 s (q208 s h14))))
  let h16 := C (fun (x : ¬p346 s) => q434 s x (C (fun (x : ¬p20 s) => q706 s (fun (x : p365 s) => q118 s x h15) x h0)))
  let h17 := C (fun (x : ¬p464 s) => q436 s x (q480 s h6) (C (fun (x : ¬p43 s) => q777 s (fun (x : p445 s) => q146 s x a2) x (C (q397 s h13)))))
  q31 s h16 h17
private theorem q1264 (s : Local) : p1167 s → ¬p386 s → ¬p474 s → ¬p443 s → False := fun a0 a1 a2 a3 =>
  let h0 := C (q1237 s )
  let h1 := C (q520 s (q137 s (C (fun (x : ¬p434 s) => q951 s x a3))))
  let h2 := q147 s (C (fun (x : ¬p446 s) => q779 s x (q441 s a2) h0))
  let h3 := C (fun (x : ¬p56 s) => q490 s (q47 s (C (fun (x : ¬p368 s) => q949 s x a1))) x h0)
  let h4 := q592 s (q164 s (C (fun (x : ¬p478 s) => q792 s x h3)))
  q581 s (fun (x : p576 s) => q254 s x a0) h4 (C (fun (x : ¬p79 s) => q554 s h2 x h1))
private theorem q1265 (s : Local) : ¬p76 s → p554 s → ¬p565 s → False := fun a0 a1 a2 =>
  let h0 := fun (x : p345 s) => q68 s x a1
  let h1 := C (q1236 s )
  let h2 := C (fun (x : ¬p14 s) => q426 s h0 x h1)
  let h3 := C (fun (x : ¬p334 s) => q390 s x h2)
  let h4 := q702 s (q117 s (C (fun (x : ¬p364 s) => q692 s x h2)))
  let h5 := fun (x : p286 s) => q1259 s x a0 (C (q669 s (q232 s a1))) (q427 s h0) (q234 s a1) (q236 s a1) (fun (x : p445 s) => q146 s x a1) h3 a2 h4 (q237 s a1)
  let h6 := C (fun (x : ¬p1167 s) => q734 s x (fun (x : p258 s) => q1263 s x h5 a1 a0 a2))
  let h7 := C (fun (x : ¬p365 s) => q706 s x (q733 s (fun (x : p376 s) => q122 s x h6)) h1)
  let h8 := C (fun (x : ¬p1268 s) => q747 s x (q716 s (q118 s h7) h5))
  let h9 := C (fun (x : ¬p1257 s) => q724 s x h5 (C (q913 s (fun (x : p1276 s) => q311 s x h6))))
  let h10 := C (fun (x : ¬p347 s) => q440 s x (C (fun (x : ¬p23 s) => q719 s (fun (x : p375 s) => q120 s x h9) x h1)))
  q1264 s h6 (fun (x : p386 s) => q127 s x h8) (q33 s h10) (q19 s h3)
private theorem q1266 (s : Local) : ¬p10 s → p332 s → ¬p343 s → False := q1265 (rotate s 8)
private theorem q1267 (s : Local) : ¬p256 s → p1156 s → ¬p1145 s → False := q1265 (mirror (rotate s 1))
private theorem q1268 (s : Local) : ¬p9 s → False := fun a0 =>
  let h0 := q421 s (q27 s (C (fun (x : ¬p331 s) => q385 s x a0)))
  let h1 := q94 s (C (q1266 s (fun (x : p10 s) => q0 s x a0) (C (fun (x : ¬p332 s) => q514 s x a0))))
  q622 s h1 h0 (C (q1244 s ))
private theorem q1269 (s : Local) : ¬p42 s → False := q1268 (rotate s 1)
private theorem q1270 (s : Local) : ¬p21 s → False := q1268 (mirror (rotate s 1))
private theorem q1271 (s : Local) : p554 s → p432 s → ¬p1167 s → False := fun a0 a1 a2 =>
  let h0 := q236 s a0
  let h1 := C (fun (x : ¬p1234 s) => q622 s x (q542 s (q144 s a1)) (C (q1244 s )))
  let h2 := C (fun (x : ¬p10 s) => q1266 s x (C (q944 s (fun (x : p323 s) => q7 s x a1))) (fun (x : p343 s) => q94 s x h1))
  let h3 := q71 s (C (fun (x : ¬p342 s) => q547 s x (C (fun (x : ¬p8 s) => q1164 s x h2 a1))))
  let h4 := q682 s h0 (q559 s h3)
  q1267 s h4 (C (fun (x : ¬p1156 s) => q712 s x h4 (C (q734 s a2)))) h0
private theorem q1272 (s : Local) : ¬p39 s → ¬p1167 s → p554 s → False := fun a0 a1 a2 =>
  q1271 s a2 (C (fun (x : ¬p432 s) => q347 s x a0)) a1
private theorem q1273 (s : Local) : p554 s → ¬p565 s → False := fun a0 a1 =>
  let h0 := C (q1236 s )
  let h1 := fun (x : p345 s) => q68 s x a0
  let h2 := C (fun (x : ¬p80 s) => q568 s a1 x (C (fun (x : ¬p76 s) => q1265 s x a0 a1)))
  let h3 := C (fun (x : ¬p576 s) => q582 s x h2)
  let h4 := C (fun (x : ¬p586 s) => q589 s x h2)
  let h5 := q254 s h3
  let h6 := q117 s (C (fun (x : ¬p364 s) => q692 s x (C (fun (x : ¬p14 s) => q426 s h1 x h0))))
  let h7 := C (q728 s (fun (x : p1258 s) => q1039 s x h0 (fun (x : p468 s) => q161 s x h4)))
  let h8 := q603 s (fun (x : p343 s) => q1261 s x h7 (C (q734 s h5)) h6 (q236 s a0))
  let h9 := C (q1114 s h0 (fun (x : p445 s) => q146 s x a0) (C (fun (x : ¬p39 s) => q1272 s x h5 a0)) h8)
  let h10 := q717 s (q118 s h9) (q689 s (q237 s a0))
  let h11 := q487 s (fun (x : p368 s) => q82 s x h4) (fun (x : p20 s) => q948 s h9 x (q427 s h1))
  q752 s (q1168 s h11 (C (q1270 s ))) (q741 s (q256 s h3) h10)
private theorem q1274 (s : Local) : p1267 s → ¬p1256 s → False := q1273 (mirror (rotate s 2))
private theorem q1275 (s : Local) : ¬p46 s → ¬p454 s → False := fun a0 a1 =>
  q1269 s (q428 s a1 a0)
private theorem q1276 (s : Local) : ¬p253 s → ¬p1145 s → False := q1275 (mirror (rotate s 0))
private theorem q1277 (s : Local) : ¬p258 s → False := fun a0 =>
  let h0 := C (fun (x : ¬p1167 s) => q734 s x a0)
  let h1 := C (fun (x : ¬p365 s) => q706 s x (q733 s (fun (x : p376 s) => q122 s x h0)) (C (q1236 s )))
  let h2 := C (q1274 s (C (fun (x : ¬p1267 s) => q1019 s x (fun (x : p1276 s) => q311 s x h0))))
  q118 s h1 h2
private theorem q1278 (s : Local) : ¬p291 s → False := q1277 (rotate s 1)
private theorem q1279 (s : Local) : ¬p24 s → False := q1277 (rotate s 2)
private theorem q1280 (s : Local) : ¬p6 s → False := q1277 (mirror (rotate s 9))
private theorem q1281 (s : Local) : ¬p39 s → False := q1277 (mirror (rotate s 0))
private theorem q1282 (s : Local) : p343 s → ¬p281 s → False := fun a0 a1 =>
  q622 s (q94 s a0) a1 (C (q1244 s ))
private theorem q1283 (s : Local) : ¬p10 s → ¬p281 s → False := fun a0 a1 =>
  q1266 s a0 (C (fun (x : ¬p332 s) => q515 s x a0 (C (q1280 s )))) (fun (x : p343 s) => q1282 s x a1)
private theorem q1284 (s : Local) : ¬p22 s → ¬p53 s → False := q1283 (mirror (rotate s 1))
private theorem q1285 (s : Local) : ¬p278 s → p342 s → False := fun a0 a1 =>
  q562 s (q72 s a1) a0 (C (q1244 s ))
private theorem q1286 (s : Local) : ¬p22 s → False := fun a0 =>
  q50 s (C (fun (x : ¬p378 s) => q495 s x a0 (C (q1279 s )))) (C (fun (x : ¬p487 s) => q499 s x (C (q1284 s a0))))
private theorem q1287 (s : Local) : ¬p10 s → False := q1286 (mirror (rotate s 1))
private theorem q1288 (s : Local) : ¬p76 s → False := q1286 (mirror (rotate s 3))
private theorem q1289 (s : Local) : ¬p20 s → ¬p367 s → False := fun a0 a1 =>
  q476 s a1 a0 (C (q1286 s ))
private theorem q1290 (s : Local) : ¬p47 s → ¬p454 s → False := q1289 (mirror (rotate s 2))
private theorem q1291 (s : Local) : ¬p80 s → ¬p565 s → False := q1289 (mirror (rotate s 3))
private theorem q1292 (s : Local) : p76 s → p1145 s → ¬p565 s → False := fun a0 a1 a2 =>
  let h0 := fun (x : p367 s) => q79 s x (C (fun (x : ¬p576 s) => q582 s x (C (fun (x : ¬p80 s) => q568 s a2 x a0))))
  let h1 := C (fun (x : ¬p465 s) => q458 s x (C (fun (x : ¬p47 s) => q1290 s x (fun (x : p454 s) => q185 s x a1))))
  q455 s (fun (x : p356 s) => q39 s x h1) (C (fun (x : ¬p20 s) => q1289 s x h0))
private theorem q1293 (s : Local) : p342 s → ¬p1232 s → False := fun a0 a1 =>
  q1285 s (q830 s a1) a0
private theorem q1294 (s : Local) : p453 s → ¬p343 s → False := q1293 (rotate s 1)
private theorem q1295 (s : Local) : p1145 s → ¬p565 s → False := fun a0 a1 =>
  q1288 s (fun (x : p76 s) => q1292 s x a0 a1)
private theorem q1296 (s : Local) : p1145 s → ¬p565 s → False := fun a0 a1 =>
  q1295 s a0 a1
private theorem q1297 (s : Local) : p1145 s → ¬p565 s → False := fun a0 a1 =>
  q1296 s a0 a1
private theorem q1298 (s : Local) : p17 s → ¬p565 s → False := fun a0 a1 =>
  let h0 := fun (x : p367 s) => q79 s x (C (fun (x : ¬p576 s) => q582 s x (C (fun (x : ¬p80 s) => q1291 s x a1))))
  let h1 := C (fun (x : ¬p47 s) => q1290 s x (q29 s (C (fun (x : ¬p345 s) => q427 s x a0))))
  q455 s (fun (x : p356 s) => q39 s x (C (fun (x : ¬p465 s) => q458 s x h1))) (C (fun (x : ¬p20 s) => q1289 s x h0))
private theorem q1299 (s : Local) : p287 s → ¬p17 s → False := fun a0 a1 =>
  q628 s (fun (x : p353 s) => q101 s x (C (fun (x : ¬p1235 s) => q646 s x a0))) a1 (C (q1287 s ))
private theorem q1300 (s : Local) : p291 s → p46 s → ¬p565 s → False := fun a0 a1 a2 =>
  q1222 s (C (fun (x : ¬p576 s) => q582 s x (C (fun (x : ¬p80 s) => q1291 s x a2)))) (C (q1286 s )) a1 (fun (x : p287 s) => q1299 s x (fun (x : p17 s) => q1298 s x a2)) a0
private theorem q1301 (s : Local) : p46 s → ¬p565 s → False := fun a0 a1 =>
  q1300 s (C (q1278 s )) a0 a1
private theorem q1302 (s : Local) : p253 s → ¬p1034 s → False := q1301 (mirror (rotate s 0))
private theorem q1303 (s : Local) : p46 s → ¬p565 s → False := fun a0 a1 =>
  q1301 s a0 a1
private theorem q1304 (s : Local) : p39 s → ¬p1145 s → ¬p46 s → False := fun a0 a1 a2 =>
  q92 s (C (q1294 s (C (fun (x : ¬p453 s) => q398 s x a2 a0)))) (C (q1302 s (C (fun (x : ¬p253 s) => q1276 s x a1))))
private theorem q1305 (s : Local) : ¬p1145 s → ¬p46 s → False := fun a0 a1 =>
  q1281 s (fun (x : p39 s) => q1304 s x a0 a1)
private theorem q1306 (s : Local) : ¬p565 s → False := fun a0 =>
  q1305 s (fun (x : p1145 s) => q1297 s x a0) (fun (x : p46 s) => q1303 s x a0)
private theorem q1307 (s : Local) : ¬p454 s → False := q1306 (rotate s 9)
private theorem q1308 (s : Local) : ¬p1145 s → False := q1306 (mirror (rotate s 1))
private theorem q1309 (s : Local) : False :=
  q185 s (C (q1307 s )) (C (q1308 s ))

def C1Strict (r : Rank) : Prop :=
  ∀ i j k l : Fin 10, i < j → j < k → k < l →
    ((r i j).val < (r i k).val ∨ (r l k).val < (r l j).val) ∧
    ((r j i).val < (r j l).val ∨ (r k l).val < (r k i).val) ∧
    ((r i l).val < (r i k).val ∨ (r j k).val < (r j l).val) ∧
    ((r l i).val < (r l j).val ∨ (r k j).val < (r k i).val)

def C4Strict (r : Rank) : Prop :=
  ∀ i a b c d : Fin 10, 0 < off i a → off i a < off i b →
    off i b < off i c → off i c < off i d →
    (r a b).val < (r a i).val ∨ (r b a).val < (r b i).val ∨
    (r b c).val < (r b i).val ∨ (r c b).val < (r c i).val ∨
    (r c d).val < (r c i).val ∨ (r d c).val < (r d i).val

theorem decagon_local_rank_unsat : ¬ ∃ r : Rank, C1Strict r ∧ C4Strict r := by
  intro hs
  rcases hs with ⟨r,h1,h4⟩
  apply q1309
  refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k l hij hjk hkl u v
    rcases (h1 i j k l hij hjk hkl).1 with h | h <;> simp only [G] at u v <;> omega
  · intro i j k l hij hjk hkl u v
    rcases (h1 i j k l hij hjk hkl).2.1 with h | h <;> simp only [G] at u v <;> omega
  · intro i j k l hij hjk hkl u v
    rcases (h1 i j k l hij hjk hkl).2.2.1 with h | h <;> simp only [G] at u v <;> omega
  · intro i j k l hij hjk hkl u v
    rcases (h1 i j k l hij hjk hkl).2.2.2 with h | h <;> simp only [G] at u v <;> omega
  · intro i a b c d ha hab hbc hcd u v w x y z
    rcases h4 i a b c d ha hab hbc hcd with h|h|h|h|h|h <;>
      simp only [G] at u v w x y z <;> omega

end D10NaturalDeduction

theorem decagon_no_directed_four_ranks :
    ¬ ∃ r : Fin 10 → Fin 10 → Fin 4,
  (∀ i j k l : Fin 10, i < j → j < k → k < l →
    ((r i j).val < (r i k).val ∨ (r l k).val < (r l j).val) ∧
    ((r j i).val < (r j l).val ∨ (r k l).val < (r k i).val) ∧
    ((r i l).val < (r i k).val ∨ (r j k).val < (r j l).val) ∧
    ((r l i).val < (r l j).val ∨ (r k j).val < (r k i).val)) ∧
  (∀ i a b c d : Fin 10, 0 < ((a.val + 10 - i.val) % 10) → ((a.val + 10 - i.val) % 10) < ((b.val + 10 - i.val) % 10) →
    ((b.val + 10 - i.val) % 10) < ((c.val + 10 - i.val) % 10) → ((c.val + 10 - i.val) % 10) < ((d.val + 10 - i.val) % 10) →
    (r a b).val < (r a i).val ∨ (r b a).val < (r b i).val ∨
    (r b c).val < (r b i).val ∨ (r c b).val < (r c i).val ∨
    (r c d).val < (r c i).val ∨ (r d c).val < (r d i).val) := D10NaturalDeduction.decagon_local_rank_unsat
