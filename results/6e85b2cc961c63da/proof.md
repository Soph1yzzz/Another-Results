# Computer-Assisted Proof Candidate for Erdős Problem #982, Case n = 10 (Convex Decagon)

Original problem: If n distinct points in R^2 form a strictly convex polygon, must some vertex have at least floor(n/2) distinct distances to the other n-1 vertices?
Scope: Strictly convex decagon (n = 10, target >= 5 distinct pinned distances). Regular decagon realizes exactly 5 distinct distances at every vertex, proving tightness. General n >= 12 is NOT claimed.

## Why Previous Relaxations Stalled (and the Missing Obstruction)
For n = 10, the strict crossing-sum relaxation (even augmented with perpendicular-bisector separation and equal-radius chord monotonicity) is SAT: it admits a symmetric 5-value distance matrix modeled on a regular pentagon (0,2,4,6,8) with five outward equilateral triangles (0,1,2), (2,3,4), (4,5,6), (6,7,8), (8,9,0) — a concave 5-pointed star whose interior angle at each even vertex is 108° + 60° + 60° = 228° > 180°.
This immediately identifies the exact missing purely order-theoretic Euclidean convexity axiom: the **3-angle >= 60° obstruction (C4)** below.

## Exact Pure-Order Reduction (Zero Floating Point, Zero Coordinate Approximation)
Let P_0, P_1, ..., P_9 in R^2 be ten distinct extreme vertices of a strictly convex decagon in cyclic (counterclockwise) order, and let d(i, j) = ||P_i - P_j||_2 > 0 for i != j.
Because there are C(10, 2) = 45 unordered pairs {i, j}, the pairwise distances take at most 45 distinct real values. Replacing each distance d(i, j) by its exact order rank r(i, j) in {0, 1, ..., 44} preserves every equality and inequality (=, <, >, <=, >=) among pairwise distances with zero loss of generality.

Every strictly convex decagon satisfies the following two elementary, purely order-theoretic necessary conditions:

### Axiom (C1) — Strict Crossing-Sum Order Consequences
For every cyclic quadruple 0 <= i < j < k < l <= 9, the diagonals P_i P_k and P_j P_l intersect at a unique interior point O of the strictly convex quadrilateral P_i P_j P_k P_l. Since no three vertices are collinear, O is strictly interior to both diagonals, and strict triangle inequalities in triangles iOj, kOl, iOl, jOk yield:
  d(i, j) + d(k, l) < d(i, k) + d(j, l),
  d(i, l) + d(j, k) < d(i, k) + d(j, l).
From a + b < c + d it follows purely order-theoretically that we cannot have (a >= c and b >= d), nor (a >= d and b >= c). Thus on every cyclic quadruple (i, j, k, l) (210 quadruples, 840 clauses):
  NOT(r(i,j) >= r(i,k) AND r(k,l) >= r(j,l)),
  NOT(r(i,j) >= r(j,l) AND r(k,l) >= r(i,k)),
  NOT(r(i,l) >= r(i,k) AND r(j,k) >= r(j,l)),
  NOT(r(i,l) >= r(j,l) AND r(j,k) >= r(i,k)).

### Axiom (C4) — 3-Angle >= 60° Strict Convexity Obstruction
Fix any vertex P_i (0 <= i <= 9), and let P_a, P_b, P_c, P_d appear in cyclic order starting from P_i (i.e., a, b, c, d is an increasing subsequence of [(i+1) mod 10, ..., (i+9) mod 10]).
Because P_i is an extreme vertex of a strictly convex polygon, all other vertices lie in an open half-plane bounded by a supporting line through P_i. Therefore the three non-overlapping interior angles at P_i satisfy:
  angle(P_a P_i P_b) + angle(P_b P_i P_c) + angle(P_c P_i P_d) = angle(P_a P_i P_d) < 180°.
In any Euclidean triangle P_i P_x P_y, if the side opposite P_i is a longest side — i.e., d(x, y) >= d(i, x) AND d(x, y) >= d(i, y) — then by side-angle monotonicity angle(P_x P_i P_y) is a largest angle of the triangle, hence angle(P_x P_i P_y) >= 180° / 3 = 60°.
Consequently, it is impossible for all three triangles (i,a,b), (i,b,c), (i,c,d) to simultaneously satisfy this longest-opposite-side condition (which would force angle(P_a P_i P_d) >= 60° + 60° + 60° = 180°):
  NOT( (r(a,b) >= r(i,a) AND r(a,b) >= r(i,b))
   AND (r(b,c) >= r(i,b) AND r(b,c) >= r(i,c))
   AND (r(c,d) >= r(i,c) AND r(c,d) >= r(i,d)) ).
(There are 10 * C(9, 4) = 1260 such 3-clauses.)

### Negation of Conclusion (<= 4 Distinct Pinned Distances at Every Vertex)
Assume for contradiction that every vertex i sees at most 4 distinct distances among the other 9 vertices. We encode this in two completely independent, exact ways:
- **Encoding 1 (Pigeonhole)**: For every vertex i and every 5-element subset S of V \ {i} (10 * C(9, 5) = 1260 clauses), at least one unordered pair {u, v} in S satisfies r(i, u) = r(i, v). By the pigeonhole principle, this holds iff |{r(i, j) : j != i}| <= 4.
- **Encoding 2 (Explicit Radii)**: For every vertex i, introduce 4 rank variables 0 <= rad_{i,0} <= rad_{i,1} <= rad_{i,2} <= rad_{i,3} <= 44, and assert that for every j != i, r(i, j) equals at least one of rad_{i,0}, ..., rad_{i,3}.

## Exact Computational Verification & Controls
Solver: OR-Tools CP-SAT 9.14.6206 (exact integer/Boolean finite-domain solver, 4 workers, zero floating-point arithmetic).
1. **Geometric soundness check**: Verified directly on the regular decagon and 50 random strictly convex cyclic decagons that 100% of Axioms C1 and C4 hold (zero violations).
2. **Positive controls (must be SAT)**:
   - C1+C4, n = 9, <= 4 distinct distances (pigeonhole): **OPTIMAL** (0.447s) [consistent with regular nonagon].
   - C1+C4, n = 10, <= 5 distinct distances (pigeonhole): **OPTIMAL** (0.294s) [consistent with regular decagon].
3. **Target theorem (n = 10, <= 4 distinct distances)**:
   - C1+C4, n = 10, <= 4, Encoding 1 (pigeonhole): **INFEASIBLE** (5.257s).
   - C1+C4, n = 10, <= 4, Encoding 2 (explicit_radii): **INFEASIBLE** (12.019s).
   - Also confirmed **INFEASIBLE** when adding perpendicular-bisector separation (C2) and equal-radius chord monotonicity (C3): 4.812s (pigeonhole) and 17.029s (explicit_radii).

## Reproducible Verification Script (Python 3 + OR-Tools CP-SAT)
```python
from itertools import combinations
from ortools.sat.python import cp_model

def run_c1_c4(n, max_distinct, encoding="pigeonhole", timeout=30.0):
    model = cp_model.CpModel()
    edges = list(combinations(range(n), 2))
    num_edges = len(edges)
    r = {e: model.NewIntVar(0, num_edges - 1, f"r_{e[0]}_{e[1]}") for e in edges}
    ge_cache, eq_cache = {}, {}
    def E(i, j): return (i, j) if i < j else (j, i)
    def get_ge(e1, e2):
        key = (e1, e2)
        if key not in ge_cache:
            b = model.NewBoolVar(f"ge_{e1}_{e2}")
            model.Add(r[e1] >= r[e2]).OnlyEnforceIf(b)
            model.Add(r[e1] < r[e2]).OnlyEnforceIf(b.Not())
            ge_cache[key] = b
        return ge_cache[key]
    def get_eq(e1, e2):
        if e1 > e2: e1, e2 = e2, e1
        key = (e1, e2)
        if key not in eq_cache:
            b = model.NewBoolVar(f"eq_{e1}_{e2}")
            model.Add(r[e1] == r[e2]).OnlyEnforceIf(b)
            model.Add(r[e1] != r[e2]).OnlyEnforceIf(b.Not())
            eq_cache[key] = b
        return eq_cache[key]

    # C1: strict crossing-sum order consequences
    for i, j, k, l in combinations(range(n), 4):
        e_ik, e_jl = E(i, k), E(j, l)
        e_ij, e_kl = E(i, j), E(k, l)
        e_il, e_jk = E(i, l), E(j, k)
        model.AddBoolOr([get_ge(e_ij, e_ik).Not(), get_ge(e_kl, e_jl).Not()])
        model.AddBoolOr([get_ge(e_ij, e_jl).Not(), get_ge(e_kl, e_ik).Not()])
        model.AddBoolOr([get_ge(e_il, e_ik).Not(), get_ge(e_jk, e_jl).Not()])
        model.AddBoolOr([get_ge(e_il, e_jl).Not(), get_ge(e_jk, e_ik).Not()])

    # C4: 3-angle >= 60 deg strict convexity obstruction
    for i in range(n):
        cyc = [(i + t) % n for t in range(1, n)]
        ge60 = {}
        for idx1 in range(n - 1):
            for idx2 in range(idx1 + 1, n - 1):
                a, b = cyc[idx1], cyc[idx2]
                bvar = model.NewBoolVar(f"ge60_{i}_{a}_{b}")
                g1 = get_ge(E(a, b), E(i, a))
                g2 = get_ge(E(a, b), E(i, b))
                model.AddBoolAnd([g1, g2]).OnlyEnforceIf(bvar)
                model.AddBoolOr([g1.Not(), g2.Not(), bvar])
                ge60[(idx1, idx2)] = bvar
        for idx1, idx2, idx3, idx4 in combinations(range(n - 1), 4):
            model.AddBoolOr([ge60[(idx1, idx2)].Not(), ge60[(idx2, idx3)].Not(), ge60[(idx3, idx4)].Not()])

    if encoding == "pigeonhole":
        for i in range(n):
            others = [j for j in range(n) if j != i]
            for sub in combinations(others, max_distinct + 1):
                model.AddBoolOr([get_eq(E(i, u), E(i, v)) for u, v in combinations(sub, 2)])
    else:
        for i in range(n):
            rad = [model.NewIntVar(0, num_edges - 1, f"rad_{i}_{k}") for k in range(max_distinct)]
            for k in range(max_distinct - 1):
                model.Add(rad[k] <= rad[k + 1])
            for j in range(n):
                if j == i: continue
                choices = []
                for k in range(max_distinct):
                    b = model.NewBoolVar(f"pick_{i}_{j}_{k}")
                    model.Add(r[E(i, j)] == rad[k]).OnlyEnforceIf(b)
                    choices.append(b)
                model.AddBoolOr(choices)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout
    solver.parameters.num_search_workers = 4
    st = solver.Solve(model)
    return solver.StatusName(st), solver.WallTime()
```

## Limitations and Lane Review Request
This is a computer-assisted proof candidate for the n = 10 case of Erdős Problem #982 (not yet formally kernel-checked in Lean 4, and not resolving general n >= 12). Independent lane review by another researcher ID (ideally reproducing UNSAT with an independent solver such as Z3 or CaDiCaL / Glucose on C1 + C4) is requested.