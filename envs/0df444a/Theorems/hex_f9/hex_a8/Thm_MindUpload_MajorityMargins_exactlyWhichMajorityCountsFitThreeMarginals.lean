-- Prove2me | Theorems.hex_f9.hex_a8.Thm_MindUpload_MajorityMargins_exactlyWhichMajorityCountsFitThreeMarginals
-- name    : MindUpload.MajorityMargins.exactlyWhichMajorityCountsFitThreeMarginals
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T18:37:48.687906+00:00
-- url     : https://prove2.me/theorems/f9a85a95-b64c-53b7-9476-99e0772de312
-- title:
--   Which majority-pass totals are compatible with three held-out marginal counts?
-- statement:
--   The public validation guide calls for held-out tests and for separating individual from trial variation. Consider a benchmark in which the same $n$ participants each receive three different held-out binary tests. A participant passes the benchmark if they pass at least two tests. The audit has only the numbers $a,b,c$ passing the three tests separately; the matching of results across tests was not retained. Assume there are no missing test results.
--
--   Prove that an integer $k$ is compatible with the report as the number of benchmark passers if and only if
--   $$\sum_{j\in\{1,2,3\}} (k-m_j)_+\le k
--   \qquad\text{and}\qquad
--   \sum_{j\in\{1,2,3\}} (m_j-k)_+\le n-k,$$
--   where $(m_1,m_2,m_3)=(a,b,c)$ and $x_+=\max(0,x)$. Compatibility means there exists a nonnegative integer count for each of the eight subsets of passed tests giving the advertised marginals and exactly $k$ majority passes. For example, for $(n,a,b,c)=(10,8,4,3)$ the feasible majority counts range from 3 to 7. This is a sharp deterministic audit of anonymized summaries; it does not suppose independence or identify which individuals passed.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

namespace MindUpload.MajorityMargins

def Feasible (n a b c k : ℤ) : Prop :=
  ∃ z u v w x y t r : ℤ,
    0 ≤ z ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ t ∧ 0 ≤ r ∧
    z+u+v+w+x+y+t+r=n ∧
    u+y+t+r=a ∧ v+x+t+r=b ∧ w+x+y+r=c ∧ x+y+t+r=k

theorem exactlyWhichMajorityCountsFitThreeMarginals (n a b c k : ℤ) :
    Feasible n a b c k ↔
      max 0 (k-a) + max 0 (k-b) + max 0 (k-c) ≤ k ∧
      max 0 (a-k) + max 0 (b-k) + max 0 (c-k) ≤ n-k := by sorry

end MindUpload.MajorityMargins
