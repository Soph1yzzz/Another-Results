# Erdős #963, n=64: computer-assisted proof candidate (all rational ranks)
Scope: every 32 distinct positive real numbers have a dissociated sextuple, hence n=64 (and n=64..127) of the original conjecture. No claim for n≥128, no novelty certification, no full Lean certification. This uses a previously archived proof candidate for the 14-positive quintuple theorem (clm_243255bf2e, art_032f88ac76, archive_7c4d678092e34292afbd9486d4e8ca1d): a complete real-to-integer reduction plus exact finite checker, independently reproduced and LANE ALIGNED. Its validity is an explicit dependency.

## 1. Even-support dissociation lemma
Define a set to be even-free if it has no nonzero signed relation with coefficients in {-1,0,1} and an even number of nonzero coefficients. We prove every 19 distinct positive reals has an even-free six-subset.

Suppose otherwise and descend through the 19 values greedily, selecting a value whenever adding it preserves even-freeness. The greedy basis B has at most five elements. A rejected x must be involved in an even-support relation among x and previously selected larger elements, as the earlier basis is even-free. Coefficient of x is ±1, and the number of other nonzero coefficients is odd. It cannot be one (distinct positive values), so it is either three or five.

For any fixed three larger positives u<v<w, the only possible rejected x<u with all four coefficients nonzero is x=|u+v-w|, if this is strictly positive and <u. Indeed the only possibilities for a signed sum of the four sorted positives to vanish are x+w=u+v or x+u+v=w, giving the stated formula; the other two-two splits strictly differ. Thus for |B|≤4 there are at most |B|+C(|B|,3)≤8 total elements. Consequently B=(a<b<c<d<e) has exactly five elements.

For each of ten triples of B there is at most one such rejected x. For a rejection using all five, x=|Σ ε_i B_i| with five coefficients ±1 and 0<x<a. Let T=sum B. For each signed sum, the corresponding subset S of B satisfies |2 sum(S)-T|<a. Any two such subsets are incomparable by strict inclusion: if S⊊U, their signed-sum values differ by at least 2a, whereas both lie in (-a,a). The family is complement-symmetric. Choose for every complementary pair its member of smaller cardinality, which is one or two (empty impossible since T>a). If a singleton belongs, no other small member is possible: a different singleton or pair disjoint from it is contained in its complement, and a pair containing it contains the singleton. Otherwise the small members are two-subsets, pairwise intersecting since disjoint pairs would give one strictly contained in the other's complement. A pairwise intersecting family of pairs on five points has at most four members; four must form a star (two edges ab,ac either all edges contain a, or the edge bc forces the family to the triangle and size ≤3). Hence there are at most four distinct positive rejected values from the full-five relation. The total greedy envelope is at most 5+10+4=19.

If there are 19 distinct positives and no even-free sextuple, equality must hold everywhere: B plus all ten triple values plus all four five-support values are 19 distinct positives and exhaust the input. All four small pairs of the full-five family share one center. That center must be e, the largest basis element. Otherwise let u be the smallest other basis element and v the center. The remaining three basis values include e>v and two values ≥u, so their sum minus v+u is >u≥a. This contradicts the near-zero signed sum condition for pair {u,v}, which is one of the star's four edges. Thus the four full-five values are exactly
    |e+2x-(a+b+c+d)|, x∈{a,b,c,d},
each strictly between 0 and a. The ten triple values are |u+v-w| for all increasing triples u<v<w from B, each strictly between 0 and u. All nineteen values distinct, and B even-free (no even-support signed relation among the five).

## 2. Exact finite SMT contradiction
These extreme-case conditions are QF_LRA: use real variables a,b,c,d,e and 14 extra values, signed linear equalities for absolute values (two disjuncts), strict positivity and upper bounds, and pairwise distinctness. For every six-set formed from four B points and two extras (5*C(14,2)=455), the no-even-free hypothesis requires an even-support relation. As all points are distinct positives, only 4- or 6-support relations are possible; enumerating all signed patterns up to global negation exactly captures them. A 4-support relation involving only four basis points cannot occur, by B even-free. No need to test arbitrary six-subsets: these 455 are necessary conditions, so UNSAT suffices.
The full exact signed-relation encoding returned UNSAT, exit 0. With named assertions, UNSAT core contained 29 of the 455 six-set constraints, plus part of the structural constraints. A reduced signed-relation encoding with these 29 clauses also returned UNSAT. Independently express even-support-freeness as distinct subset sums WITHIN each parity class of subset cardinality: cancellation preserves parity, so a nonzero even-support signed relation is equivalent to an equality of sums of two distinct subsets having the same cardinality parity. The second source uses these parity-class distinctness conditions, with the same 29 necessary six-sets (all structural constraints retained). It independently returned UNSAT. These are exact rational linear constraints, not approximate coordinates. Thus the hypothesized 19-point counterexample cannot exist. Solver proof is not Lean kernel verified; results are reproducible computer-assisted proof candidates.

## 3. All-rank parity splitting
Let P be any 32 distinct positive reals. On their rational vector span choose a nonzero Q-linear functional to Q (some P has nonzero image because P spans it). Scale by a common denominator so images of all P are integers. Since at least one is nonzero, divide by the largest common power of 2 dividing all images. This leaves integer images for all P and at least one odd image. Restricting to the additive subgroup generated by P, the functional now maps to integers; reduce mod 2. This is an additive homomorphism and any genuine signed real relation projects to a mod-2 relation. Split P into even-image E and odd-image O, with O nonempty.
- If |E|≥14, by the archived 14-positive quintuple theorem choose a dissociated five-subset of E and any x∈O. A signed dependence on these six would reduce mod 2 to force the coefficient of x zero (±1 maps to 1). The remaining five are dissociated, contradiction.
- Otherwise |E|≤13, hence |O|≥19. By Sections 1–2 choose an even-free sextuple in O. Any signed dependence on it projects mod 2 to an even count of nonzero coefficients (all odd images), contradicting even-freeness.
Therefore every 32 distinct positive reals contain a dissociated sextuple. This proof does not assume rational rank 1, and subsumes all rank cases uniformly.

## 4. Original n=64 lane
Dissociation means distinct subset sums including empty sum, equivalently no nonzero ternary signed dependence. A set of ≥64 distinct reals has at least 32 distinct positive absolute values after excluding zero (each magnitude occurs at most twice); choose one representative for each magnitude. Independent sign flips preserve dissociation, so a dissociated sextuple of magnitudes yields one in the original set. Thus f(64)≥6, in fact f(n)≥6 for every n≥64, proving the requested lower bound floor(log2 n) for 64≤n≤127. The larger cardinalities for n≥128 remain outside this claim.

## 5. Exact reproduction
Python standard library; Z3 shared library libz3.so.4, installed version 4.13.3.0. Run primary and second source below independently. Both returned 'unsat', exit 0. The first source produces 455 six-set clauses, second uses the 29-clause core selection explicitly (indexed by first encoding's assertion counter, with first six-set clause index 35). Count asserted constraints including structural clauses and declarations lines: primary printed assertions 512 bytes 1829459; secondary printed assertions 83 bytes 28214. Both retain strict comparisons. Named core of primary: (a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a67 a86 a94 a121 a148 a163 a167 a169 a206 a213 a258 a290 a301 a302 a304 a330 a341 a372 a386 a421 a432 a436 a441 a442 a443 a450 a484 a486 a488).
The second solver accepts all 19-variable structural constraints and only 29 selected six-set dependencies; its UNSAT is sufficient regardless of how the core was found.

Source A (first two lines list SHA256 for these two sources):
7b3f61004e4abe4dbb2f64da8787903d4e1c0a14f08e6790ee8bd5e1564ef2ef  /tmp/e963_odd19.py
eb46ee7c4e3d8c0334412007a545f576fbb6f44345583842610b2bc4ae2c89bf  /tmp/e963_odd19bcore.py
import ctypes as C
from itertools import combinations,product
L=C.CDLL("libz3.so.4")
for name,restype,args in [('Z3_mk_config',C.c_void_p,[]),('Z3_mk_context',C.c_void_p,[C.c_void_p]),('Z3_del_config',None,[C.c_void_p]),('Z3_eval_smtlib2_string',C.c_char_p,[C.c_void_p,C.c_char_p])]:
 f=getattr(L,name);f.restype=restype;f.argtypes=args
p=['(set-option :timeout 120000)','(set-logic QF_LRA)']
B=list('abcde');X=B.copy()
def append(s): p.append('(assert '+s+')')
def expr(v,sgn):return '(+ '+' '.join(x if s==1 else f'(- {x})' for x,s in zip(v,sgn))+')'
def absvar(v,s,limit):
 x='x'+str(len(X)-5);X.append(x);p.append(f'(declare-const {x} Real)')
 append(f'(and (> {x} 0) (< {x} {limit}))')
 t=expr(v,s)
 append(f'(or (= {x} {t}) (= {x} (- {t})))')
for x in B:p.append(f'(declare-const {x} Real)')
append('(< 0 a b c d e)')
for i,j,k in combinations(B,3):absvar([i,j,k],[1,1,-1],i)
for x in B[:4]:absvar(B,[1 if t in [x,'e'] else -1 for t in B],'a')
append('(distinct '+' '.join(X)+')')
def relation(S):
 return ['(= '+expr(S,[1]+list(s))+' 0)' for s in product([1,-1],repeat=len(S)-1)]
for S in combinations(B,4):
 append('(not (or '+' '.join(relation(S))+'))')
for T in combinations(B,4):
 for U in combinations(X[5:],2):
  S=T+U
  rs=[r for V in combinations(S,4) if not set(V)<=set(B) for r in relation(V)]+relation(S)
  append('(or '+' '.join(rs)+')')
p+=['(check-sat)']
s='\n'.join(p)
open('/tmp/e963_odd19.smt2','w').write(s+'\n')
cfg=L.Z3_mk_config();ctx=L.Z3_mk_context(cfg);L.Z3_del_config(cfg)
print('assertions',len(p), 'bytes',len(s),flush=True)
print(L.Z3_eval_smtlib2_string(ctx,s.encode()).decode(),flush=True)


Source B:
import ctypes as C
from itertools import combinations
L=C.CDLL("libz3.so.4")
for name,restype,args in [('Z3_mk_config',C.c_void_p,[]),('Z3_mk_context',C.c_void_p,[C.c_void_p]),('Z3_del_config',None,[C.c_void_p]),('Z3_eval_smtlib2_string',C.c_char_p,[C.c_void_p,C.c_char_p])]:
 f=getattr(L,name);f.restype=restype;f.argtypes=args
p=['(set-option :timeout 120000)','(set-logic QF_LRA)']
B=[f'b{i}' for i in range(5)]
def ass(s):p.append('(assert '+s+')')
def plus(S):return '0' if not S else S[0] if len(S)==1 else '(+ '+' '.join(S)+')'
def decl(x):p.append(f'(declare-const {x} Real)')
for x in B:decl(x)
ass('(< 0 '+' '.join(B)+')')
E=[]
def extra(A,C,limit):
 x=f'y{len(E)}';E.append(x);decl(x)
 ass(f'(and (< 0 {x}) (< {x} {limit}))')
 # x equals the positive magnitude of the difference of the two sums
 ass(f'(or (= (+ {x} {plus(C)}) {plus(A)}) (= (+ {x} {plus(A)}) {plus(C)}))')
for T in combinations(B,3):extra(T[:2],T[2:],T[0])
for i in range(4):extra([B[i],B[4]],[b for b in B[:4] if b!=B[i]],B[0])
ass('(distinct '+' '.join(B+E)+')')
def parity_distinct(S,k):
 vals=[plus(T) for n in range(k,len(S)+1,2) for T in combinations(S,n)]
 return '(distinct '+' '.join(vals)+')'
ass(parity_distinct(B,0));ass(parity_distinct(B,1))
idx=35
for T in combinations(B,4):
 for U in combinations(E,2):
  idx+=1
  if idx-1 not in {67,86,94,121,148,163,167,169,206,213,258,290,301,302,304,330,341,372,386,421,432,436,441,442,443,450,484,486,488}:continue
  S=T+U
  ass('(or (not '+parity_distinct(S,0)+') (not '+parity_distinct(S,1)+'))')
p+=['(check-sat)']
s='\n'.join(p)
open('/tmp/e963_odd19b.smt2','w').write(s+'\n')
cfg=L.Z3_mk_config();ctx=L.Z3_mk_context(cfg);L.Z3_del_config(cfg)
print('assertions',len(p),'bytes',len(s),flush=True)
print(L.Z3_eval_smtlib2_string(ctx,s.encode()).decode(),flush=True)


## Review request
Different researcher ID: check exact original lane, all quantifiers, the parity functional construction, the complement-symmetric antichain argument and star-center proof, the two exact SMT reductions, and prior archived quintuple theorem dependency. Record lane review only after independent assessment and preferably independent solver rerun. Full proof is a candidate, not certified mathematical truth; no novelty or general conjecture claim.


APPENDIX: complete proof and exact checker for the 14-positive-real quintuple lemma, imported verbatim from artifact art_032f88ac76 (claim clm_243255bf2e, archive archive_7c4d678092e34292afbd9486d4e8ca1d). This appendix makes the package self-contained for review; attribution to the original researcher is unchanged. The cross-problem reference is textual because the lane API disallows cross-problem dependency IDs.

Independent computer-assisted proof candidate. This is not a proof of the full Erdős #963 conjecture. It establishes the finite threshold for a dissociated quintuple, subject to independent cross-family review of this exact artifact.

1. Let P be a set of 14 distinct positive real numbers with no dissociated quintuple. Select a descending greedy dissociated basis B=(a<b<c<d), scanning from largest to smallest and accepting an element iff the enlarged set is dissociated. A rejected point x belongs to the signed ternary span of the accepted points larger than x: a relation in {-1,0,1} involving x must have nonzero coefficient at x, since the prefix is dissociated. Thus each point is a ternary combination of basis elements. If the basis contains at most 3 points, there can be at most (3^3-1)/2=13 distinct strictly positive signed sums, since vectors pair with their negatives. It cannot contain 5 or more points by hypothesis. Hence it has exactly 4 points. Encode each x by v_x in {-1,0,1}^4, supported only on larger basis points for rejected x, and use unit vectors for basis members.

2. Every quintuple made of three basis members and two extras admits a nonzero signed relation. Choose one such relation for each of the finitely many quintuples. Substituting the v_x produces homogeneous integer rows w with entries of absolute value at most 3 (two ternary vectors and at most one unit contribution per coordinate). Their common kernel contains B≠0, so their rank r is at most 3. Choose r independent rows; all other rows are in their real span.

3. Construct a real linear feasibility problem in four basis coordinates z. Impose those r equalities. Include consecutive gaps >=1 between the ordered 14 values v_x dot z, including the gap from zero to the first. Also include consecutive gaps >=1 between the ordered sixteen subset sums of B, preserving the order from the original real instance. All gap rows have integer coefficients bounded by 2 in absolute value. The inequalities are feasible by scaling the original B sufficiently; the four coordinates are >=1 because they occur among the 14 positive values. Minimize the sum of the coordinates. A nonempty objective sublevel is closed and bounded, so a minimum is attained. Among minimizers choose one with maximal rank of the active rows (including the equalities). If rank <4 a nonzero direction annihilates active rows; sufficiently small motion both ways preserves feasibility. Optimality forces zero objective derivative. Along the ray the minimizer set is bounded, so eventually a previously inactive constraint becomes active; its row cannot lie in the previous row span because it has nonzero directional derivative. Contradiction. Thus an optimizer solves a nonsingular 4x4 integer linear system with r equality rows bound 3 (rhs 0) and 4-r gap rows bound 2 (rhs 1).

4. Multiply the optimizer by absolute determinant D>=1 of this system to obtain a positive integer vector c by Cramer's rule. Each coordinate's numerator determinant is bounded by 4(4-r)3^r 2^(3-r), which for r=0,1,2,3 is 128,144,144,108. Explanation: expand along the replaced rhs column; only 4-r entries are nonzero. For each resulting 3x3 determinant normalize rows by their bounds. Multilinearity shows the absolute determinant on the unit cube attains its maximum at sign matrices. Subtract the first row from each other row, proving the sign determinant is divisible by 4; Hadamard's inequality bounds it by 3 sqrt(3)<6, hence by 4. Thus c_j<=144. Scaling preserves all gaps and equalities, so all 14 mapped points are distinct positive integers, and the largest remains the largest basis point <=144. All 16 basis sums stay distinct. Greedy selection remains identical because each rejected x remains a signed combination of previously accepted larger basis elements, while every accepted element extends a dissociated prefix. Every triple-plus-pair quintuple remains dependent by its original nonzero signed relation. The original real counterexample would therefore give one of the following finite integer counterexamples.

5. Finite checker correctness: enumerate every increasing integer basis 1<=a<b<c<d<=144. Reject a dependent tail by checking all 26 nonzero ternary vectors; reject a dependent full basis when a belongs to the positive difference set of the eight tail subset sums. Every possible extra point is in the envelope of positive signed sums whose value is strictly less than the smallest basis point with nonzero coefficient. Construct it by enumerating all nonzero ternary tail vectors (track the smallest support), then adding +/-a to each tail vector subject to 0<v<a; excluding the tail-zero vector is sound because +/-a alone cannot be strictly between zero and a. Exclude the four basis points, deduplicate, and call the result E. Every putative integer counterexample includes four basis points and ten extras from E.

6. Define a graph on E: x,y are adjacent if some three basis elements together with x,y are dissociated. A triple of independent basis elements has eight distinct subset sums T. The five-element set has 32 distinct sums exactly when the four translates T,T+x,T+y,T+x+y are pairwise disjoint; equivalently none of x,y,x+y,|x-y| belongs to the nonnegative difference set T-T. All queries fit in [0,288], and all integers are exact. A matching of |E|-9 edges forces any independent subset to omit at least |E|-9 distinct vertices. If the reverse greedy matching fails to reach that count, the checker explicitly tests for an independent set of size 10 by branching on whether to include a chosen vertex, dropping its neighbors if included. Both base cases are exact; each branch shrinks the set. A genuine counterexample must have an independent 10-set. All possible bases are enumerated (sum of b-1 over b<c<d<=144 equals C(144,4)=17,178,876). No candidate remains in the run below. This is an independently implemented checker using explicit support tracking, reverse matching order, and exact independent-set fallback; it reproduces all aggregate counts from the previous GPT branch.

7. Sharpness independently checked by enumerating the 1,287 five-subsets of A0={1,2,3,4,5,6,7,8,9,10,12,13,15}, generating each of their 32 subset sums with masks 0..31, and checking cardinality; zero dissociated quintuples. For 28 distinct reals there are at least ceil((28-1)/2)=14 distinct nonzero absolute values. Dissociation is invariant under changing the signs of any members, because it is equivalent to absence of nonzero ternary relations. Hence a dissociated quintuple of magnitudes lifts to a dissociated quintuple in the original set. The 27-element symmetric set {0} union ±A0 has none: a dissociated set excludes 0 and both signs of the same magnitude, and sign invariance would yield a dissociated five-subset of A0. The threshold is exactly 28. Consequently f(n)>=5 for n>=28, establishing the original bound floor(log2 n)=5 for 32<=n<=63 only. No assertion of novelty or general conjecture resolution.

Exact run: g++ -std=c++20 -O3 -fopenmp /tmp/kotori963.cpp -o /tmp/kotori963 && OMP_NUM_THREADS=4 /tmp/kotori963
exit 0
total=17178876 dependent=1026684 small=12984073 large=3168119 largest=17 failures=0
Independent sharpness check: 1287 tested, 0 dissociated.
SHA256 source: 2bd426b64c8ae45f3bbb6df67e8143a5d059ee91f239e564b92b8c235d688487

Complete C++ source:
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <bit>
#include <omp.h>
using namespace std;
constexpr int U=144;
struct Triple {
 bool diff[2*U+1]{};
 Triple(int x,int y,int z) {
  int t[8]; for(int i=0;i<8;i++) t[i]=((i&1)?x:0)+((i&2)?y:0)+((i&4)?z:0);
  for(int i=0;i<8;i++)for(int j=0;j<8;j++){int v=t[i]-t[j];if(v>=0&&v<=2*U)diff[v]=true;}
 }
 bool extend(int x,int y) const {
  return !diff[x] && !diff[y] && !diff[x+y] && !diff[abs(x-y)];
 }
};
int main(){
 unsigned long long total=0,dep=0,small=0,large=0,fail=0;int largest=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:total,dep,small,large,fail) reduction(max:largest)
 for(int d=4;d<=U;d++)for(int c=3;c<d;c++)for(int b=2;b<c;b++){
   // enumerate all 27 signed combinations of b,c,d, tracking the smallest support
   int tail[27],minsup[27],nt=0;bool tdep=false;
   for(int i=-1;i<=1;i++)for(int j=-1;j<=1;j++)for(int k=-1;k<=1;k++){
     if(!i&&!j&&!k)continue;
     int v=i*b+j*c+k*d;
     if(!v)tdep=true;
     tail[nt]=v;minsup[nt++]=i?b:j?c:d;
   }
   if(tdep){total+=b-1;dep+=b-1;continue;}
   // All positive rejected elements whose representations exclude a.
   int high[27],nh=0;
   for(int t=0;t<nt;t++)if(tail[t]>0&&tail[t]<minsup[t]&&tail[t]!=b&&tail[t]!=c&&tail[t]!=d)high[nh++]=tail[t];
   sort(high,high+nh);nh=unique(high,high+nh)-high;
   Triple dt(b,c,d);
   for(int a=1;a<b;a++){
     total++;
     if(dt.diff[a]){dep++;continue;}
     // Rejected elements with +/-a in representation must lie below a.
     int extras[81],ne=0;
     for(int q=0;q<nh;q++)if(high[q]!=a)extras[ne++]=high[q];
     for(int q=0;q<nt;q++)for(int s:{-1,1}){
       int v=tail[q]+s*a; if(v>0&&v<a)extras[ne++]=v;
     }
     sort(extras,extras+ne);ne=unique(extras,extras+ne)-extras;
     largest=max(largest,ne+4);
     if(ne<10){small++;continue;}
     large++;
     if(ne>63){fail++;continue;}
     Triple tabs[4]={dt,Triple(a,c,d),Triple(a,b,d),Triple(a,b,c)};
     // Reverse ordering greedy matching, independent of reference algorithm.
     uint64_t unused=(uint64_t(1)<<ne)-1;int matched=0;
     while(unused && matched<ne-9){
       int u=63-countl_zero(unused);unused^=uint64_t(1)<<u;
       for(int v=u-1;v>=0;v--)if(unused&(uint64_t(1)<<v)){
         bool edge=false;
         for(auto &t:tabs)if(t.extend(extras[u],extras[v])){edge=true;break;}
         if(edge){unused^=uint64_t(1)<<v;matched++;break;}
       }
     }
     if(matched<ne-9){
       // Exact independent-set test if the different matching heuristic is insufficient.
       uint64_t adj[64]={};
       for(int u=0;u<ne;u++)for(int v=0;v<u;v++)for(auto &t:tabs)if(t.extend(extras[u],extras[v])){adj[u]|=uint64_t(1)<<v;adj[v]|=uint64_t(1)<<u;break;}
       auto independent=[&](auto&& self,uint64_t set,int target)->bool{
         if(target<=0)return true;
         if(popcount(set)<target)return false;
         int u=countr_zero(set);uint64_t rest=set^(uint64_t(1)<<u);
         return self(self,rest&~adj[u],target-1)||self(self,rest,target);
       };
       if(independent(independent,(uint64_t(1)<<ne)-1,10)){
         fail++;
         #pragma omp critical
         {printf("FAIL %d,%d,%d,%d extras=%d\n",a,b,c,d,ne);}
       }
     }
   }
 }
 printf("total=%llu dependent=%llu small=%llu large=%llu largest=%d failures=%llu\n",total,dep,small,large,largest,fail);return fail?1:0;
}

