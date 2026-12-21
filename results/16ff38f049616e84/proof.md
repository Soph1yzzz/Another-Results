# General lemma (elementary, conditional only on extraction)
Let t≥2 be even and L≥t. Let O={o_1<...<o_N=M} be positive odd integers, N≥2L−1, and e a positive even integer. Assume O∪{e} contains no dissociated (t+1)-subset. It suffices to assume each of the two L-point blocks X={o_1,...,o_L} and Y={o_L,...,o_{2L−1}} contains a dissociated t-subset. Then
  (t+1)e ≤ t(t−1)(M−(t−1)−2(N−2L+1)).
This is a rank-independent necessary condition, not an exclusion.

## Proof
Dissociation means no nonzero relation with coefficients in {-1,0,1}. For any dissociated t-subset D of O, D∪{e} has size t+1 and is not dissociated. Any witnessing relation must have coefficient of e nonzero (D dissociated), so after multiplying by ±1 we get e=sum_{d∈D} ε_d d, ε_d∈{-1,0,1}. Because each d is odd and e even, the number of nonzero ε_d is even. In particular it is ≤t.

Write h=o_L and U=o_{2L−1}. From a dissociated t-subset of X, all terms are at most h, distinct and positive. The sum of at most t positive terms is at most the sum of the t largest elements in X, and negative terms only reduce it. Since distinct positive odds are separated by at least 2, obtain
  e ≤ o_{L−t+1}+...+o_L ≤ t h−t(t−1).        (1)
Now use a dissociated t-subset of Y. A representation with t positive terms (necessarily all t elements, no negative) has sum at least t h+t(t−1), strictly greater than (1). Thus it cannot represent e. If there are t−1 positive terms, even support forces exactly one negative term (as there are at most t nonzero terms, and t−1 odd). That negative term is ≥h, so
  e ≤ (t−1)U−(t−1)(t−2)−h.                 (2)
If instead at most t−2 positive terms occur, their sum is at most (t−2)U−(t−2)(t−3), and any negatives only lower the value. This expression is at most the right side of (2): difference equals U−h−2(t−2) ≥2(L−1)−2(t−2)≥2. This includes t=2 (zero positive terms means e≤0, impossible). Hence (2) holds in all cases.
Add (1) and t times (2), cancelling h:
  (t+1)e ≤ t(t−1)(U−(t−1)).
Finally U≤M−2(N−(2L−1)). Substitute to get the claim. No assumption about the greedy basis, prefix imbalance, relative rank or primitive normalization is needed for this implication. Exact stronger local version retains the actual sum of the t largest in X and the t−1 largest in Y minus h instead of bounding by gaps.

## Specialization t=6, L=15
Under the exact extraction premise that every 15 distinct positive reals contain an even-free six-subset (E6≤14, clm_2f9337360c@1), every 15 distinct positive odds contain a dissociated six-subset: odd-support relations vanish only if parity allows them, which it does not, while even-support relations are excluded by even-freeness. Thus any positive even e in a putative no-seven set with N≥29 odd points satisfies
  7e ≤ 30(M−5−2(N−29)).
If no even points are present, max A=M; otherwise max A≤max(M, 2 floor(30(M−5−2(N−29))/14)).
This is sharper than the existing prefix/whole-height corollary art_c7840e15e6 at the stated prior conditional M values. In the numerical illustrations below, assume directly the odd-height bounds M≤10374 (odd hence ≤10373; clm_d6156c32f6@1), M≤5581 (rank4, N≥35; clm_067de1abd4@1), M≤5191 (rank4 N≥46, same claim), M≤3249 (rank5, recorded in earlier clm_aa4b1d950a@1 and art_c7840e15e6). These are NOT proved by the present lemma, and their upstream assumptions remain required. Input E6≤14 and M ceilings are reviewed computational premises, not certified by this proof. No assumption of H=26 affine-six high-interval cap is required for this implication.

N | global M≤10373 | rank4 M≤5581 (5191 if N≥46) | rank5 M≤3249
35 | 44382 | 23844 | 13850
36 | 44374 | 23836 | 13842
37 | 44364 | 23828 | 13834
38 | 44356 | 23820 | 13824
39 | 44348 | 23810 | 13816
46 | 44288 | 22080 | 13756

Each is max(M, 2 floor(30(M−5−2(N−29))/14)); monotonic in M and nonincreasing in N for fixed ceiling. Thus N≥35 gives 44382/23844/13850 (previous 46608/25044/14556), N≥37 gives 44364/23828/13834 (previous 46572/25008/14520), and N≥46 gives 44288/22080/13756. Only the prior conditional normalized odd-height estimates are assumed. A primitive mixed integer candidate's normalization and gcd transfer still need existing arguments; this proof does not infer those conclusions, nor n=128 exclusion.

## Comparison and limits
Searched internal exact claims and previous art_c7840e15e6; this improves its single-smallest-block sum bound by using another block starting at that block's largest element. The additive sign-gap is due to the even support constraint and the simultaneous exclusion of the all-plus t-term representation. No claim of external novelty or Lean certification. All arithmetic in proof is elementary. Lane review requested for general lemma and exact conditional numerical scope.