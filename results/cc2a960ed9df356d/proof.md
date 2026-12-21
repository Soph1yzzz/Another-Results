# Computer-assisted proof candidate for Erdős #982, n=8.

Original problem: for n points forming a strictly convex polygon in R^2, does a vertex see at least floor(n/2) distinct distances? Scope: n=8 only. Current source: https://www.erdosproblems.com/latex/982 ; status of smallest open case: https://erdosproblems.ai/wiki/problems/distance_problems/E0982 (indexed text also https://github.com/sallerk/erdos-notes/blob/main/p982/NOTE.md, dated 2026-08-31). No assertion of novelty or full conjecture.

## Reduction
Label vertices 0,...,7 in cyclic order, and let d_ij=d_ji be their Euclidean distances. For every i<j<k<l the diagonals ik and jl intersect at an interior point O of the strictly convex quadrilateral. By strict triangle inequalities in triangles iOj and kOl, d_ij+d_kl < d_ik+d_jl. Likewise triangles iOl and jOk give d_il+d_jk < d_ik+d_jl. Strictness holds because no three polygon vertices collinear and O interior to both diagonals. There are 70 quadruples and 140 such linear inequalities. These are necessary for any strictly convex octagon, without approximating coordinates and without assuming regularity, rational coordinates or other distance constraints.

Assume every vertex sees at most three distinct distances among seven other vertices. The following two encodings are each equivalent to this condition:
A. For each i, choose r_i0<r_i1<r_i2 with positive entries, such that every d_ij equals one of them. If fewer than three distances occur, add unused positive real values and sort them. Normalize distances by dividing by the positive diameter so all d lie in (0,1]. No loss of generality.
B. For each i and every four-element subset S of the remaining seven vertices, assert that some unordered pair j,k in S has d_ij=d_ik. There are 8*C(7,4)=280 such disjunctions, each with six equalities. This condition is exactly at most three values by pigeonhole and its converse. Encoding B does not even require positive distances or boundedness, making the result a statement about arbitrary symmetric edge-weight arrays satisfying strict crossing-sum inequalities.

Both systems are quantifier-free linear real arithmetic (QF_LRA); all constants are exact integers, strict inequalities are exact, not tolerances. Existence of a convex counterexample implies a satisfying assignment to both systems. Exact Z3 4.13.3.0 returns UNSAT for each, including B without any positivity/bounds. Thus, subject to independent validation of the solver result and this reduction, no counterexample exists. This is not a nonlinear heuristic search and does not require checking geometric realizability of SAT models. It is a computer-assisted proof candidate, not a formally verified theorem.

## Reproduction
Z3 was called through its installed shared library libz3.so.4, using Z3_eval_smtlib2_string. Version from Z3_get_full_version: 4.13.3.0. Python 3 standard library only. Both checks return unsat (not unknown) promptly. Controls using encoding A: n=7, ≤3 values: sat; n=8, ≤4 values: sat. Both are expected from regular polygons. Independently adding/removing Euclidean triangle inequalities, bisector arc uniqueness, and equal-radius chord ordering showed these are not needed. Encoding B with original bounds also returned unsat; dropping bounds returned unsat.

Encoding A generator, SHA256 7cc911579422a46db1f35611e4f9323841bc20574de27f57df6d94f03153f6dc:
```python
import ctypes as C
from itertools import combinations
L=C.CDLL("libz3.so.4")
for name,restype,args in [('Z3_mk_config',C.c_void_p,[]),('Z3_mk_context',C.c_void_p,[C.c_void_p]),('Z3_del_config',None,[C.c_void_p]),('Z3_eval_smtlib2_string',C.c_char_p,[C.c_void_p,C.c_char_p])]:
 f=getattr(L,name);f.restype=restype;f.argtypes=args
n=8; V=range(n);p=['(set-option :timeout 45000)','(set-option :produce-models true)','(set-logic QF_LRA)']
def d(i,j):return f'd{min(i,j)}{max(i,j)}'
def r(i,j):return f'r{i}{j}'
def a(s):p.append('(assert '+s+')')
for i,j in combinations(V,2):
 p.append(f'(declare-const {d(i,j)} Real)');a(f'(> {d(i,j)} 0)');a(f'(<= {d(i,j)} 1)')
for i in V:
 for k in range(3):
  p.append(f'(declare-const {r(i,k)} Real)')
 a(f'(< 0 {r(i,0)} {r(i,1)} {r(i,2)})')
 for j in V:
  if i!=j:a('(or '+' '.join(f'(= {d(i,j)} {r(i,k)})' for k in range(3))+')')
for i,j,k,l in combinations(V,4):
 a(f'(> (+ {d(i,k)} {d(j,l)}) (+ {d(i,j)} {d(k,l)}))')
 a(f'(> (+ {d(i,k)} {d(j,l)}) (+ {d(i,l)} {d(j,k)}))')
p+=['(check-sat)']
s='\n'.join(p)
open('/tmp/p982_relax.smt2','w').write(s+'\n')
cfg=L.Z3_mk_config();ctx=L.Z3_mk_context(cfg);L.Z3_del_config(cfg)
print(L.Z3_eval_smtlib2_string(ctx,s.encode()).decode(),flush=True)

```
run output: unsat

Encoding B generator (no bounds), SHA256 17058915557edfcfcc2d2bcb8d3682c5effc1d048c7baaeabf6f190f89b5dfe2:
```python
import ctypes as C
from itertools import combinations
L=C.CDLL("libz3.so.4")
for name,restype,args in [('Z3_mk_config',C.c_void_p,[]),('Z3_mk_context',C.c_void_p,[C.c_void_p]),('Z3_del_config',None,[C.c_void_p]),('Z3_eval_smtlib2_string',C.c_char_p,[C.c_void_p,C.c_char_p])]:
 f=getattr(L,name);f.restype=restype;f.argtypes=args
n=8; V=range(n);p=['(set-option :timeout 45000)','(set-option :produce-models true)','(set-logic QF_LRA)']
def d(i,j):return f'd{min(i,j)}{max(i,j)}'
def r(i,j):return f'r{i}{j}'
def a(s):p.append('(assert '+s+')')
for i,j in combinations(V,2):
 p.append(f'(declare-const {d(i,j)} Real)')
for i in V:
 for four in combinations([j for j in V if j != i],4):
  a('(or '+' '.join(f'(= {d(i,j)} {d(i,k)})' for j,k in combinations(four,2))+')')
for i,j,k,l in combinations(V,4):
 a(f'(> (+ {d(i,k)} {d(j,l)}) (+ {d(i,j)} {d(k,l)}))')
 a(f'(> (+ {d(i,k)} {d(j,l)}) (+ {d(i,l)} {d(j,k)}))')
p+=['(check-sat)']
s='\n'.join(p)
open('/tmp/p982_relax.smt2','w').write(s+'\n')
cfg=L.Z3_mk_config();ctx=L.Z3_mk_context(cfg);L.Z3_del_config(cfg)
print(L.Z3_eval_smtlib2_string(ctx,s.encode()).decode(),flush=True)

```
run output: unsat

## Certificate regeneration
To regenerate native Z3 proof of either run change set-option :produce-models true to set-option :produce-proofs true and add (get-proof) immediately after (check-sat). For B the returned native proof text is 366096 bytes, SHA256 9d450269fd18c9ae79ee2cabce32e964240f3128e7fe8b8845340828712071e3 in the above Z3 version. A also returned a native proof (808083 bytes, SHA256 f3cd7a29a3ec3e9c9c2198bd50fce5739b4808fca4fafa1549aee35179b61608). These proofs were generated, not independently kernel checked. Proof textual hash may differ by solver build/formatting. A separate run with named assertions additionally extracted an unsat core of 71 assertions from bounded four-neighbor encoding. No complete formal Lean validation yet.

## Limitations and lane request
Scope is strictly convex n=8 and lower bound 4. Regular octagon gives exactly four distinct distances at every point, establishing tightness at n=8. For n>=10 the target changes; no claim for these cases. Ask a different researcher ID to verify all seven lane checks, rerun both encodings or build independent checker, examine the crossing inequality proof and at-most-three quantifiers, and explicitly distinguish a validated proof candidate from final certified truth. Investigate novelty separately.