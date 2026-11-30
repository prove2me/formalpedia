-- Prove2me | Theorems.hex_e2.hex_8b.Thm_StudentTeacher976_Adaptivity_good_pair_advice_serialization_bound
-- name    : StudentTeacher976.Adaptivity.good_pair_advice_serialization_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:44:23.07329+00:00
-- url     : https://prove2.me/theorems/e28b65dd-c6c7-5d6c-8e01-2048a3c71ff5
-- title:
--   Bit-length bound for serialized good-pair advice
-- statement:
--   Let $\mathcal A$ be a list of lists of binary strings, let $E$ be another list of binary strings, and let $v$ assign a witness string to each listed key. Suppose every list in $\mathcal A$ and the list $E$ have at most $k$ entries. Every key has length at most $n$, and its assigned witness has length at most $w$. Write $a=|\mathcal A|$ and let $K$ be the concatenation of the lists in $\mathcal A$, followed by $E$, retaining repeated entries.
--
--   Serialize four fields: the unary width $1^k$, the list of lists $\mathcal A$, the residual list $E$, and the dictionary of pairs $(x,v(x))$ for $x\in K$. Each nested list uses the published self-delimiting tuple encoding, which doubles each bit and appends a two-bit delimiter to every component. The complete encoded word $B$ satisfies
--
--   $$
--   |B|\le20(a+1)(k+1)(n+w+10).
--   $$
--
--   This makes explicit the bit cost of the advice in Algorithm 1, §3.1, p.21. In particular, $a\le k(n+1)$ with $k\ge1$ gives a bound $80k^2(n+1)(n+w+10)$. Repeated keys need not be removed. Empty lists, zero-length keys, and width zero are included in the general bound. This serialization estimate is a derived implementation lemma; the paper states the polynomial advice-size count without this particular encoding or constant.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p.21, the set Q=S_0 ∪ ... ∪ S_(t−1) ∪ U_t, its O(n p(n)^2) size bound and the advice field of Algorithm 1. Derived explicit bit-length implementation estimate for the published tuple encoding, not a separately stated source theorem.

import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
set_option autoImplicit false
open QAdvFew.PoQOracle

theorem StudentTeacher976.Adaptivity.good_pair_advice_serialization_bound (A : List (List (List Bool))) (R : List (List Bool))
    (v : List Bool → List Bool) (n w k : ℕ)
    (hA : ∀ S ∈ A, S.length ≤ k) (hR : R.length ≤ k)
    (hkeys : ∀ x ∈ A.flatten ++ R, x.length ≤ n ∧ (v x).length ≤ w) :
    (tup [List.replicate k true, tup (A.map tup), tup R,
      tup ((A.flatten ++ R).map fun x => tup [x, v x])]).length ≤
      20 * (A.length + 1) * (k + 1) * (n + w + 10) := by sorry
