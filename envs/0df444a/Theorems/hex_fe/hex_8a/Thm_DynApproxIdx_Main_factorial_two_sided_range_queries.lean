-- Prove2me | Theorems.hex_fe.hex_8a.Thm_DynApproxIdx_Main_factorial_two_sided_range_queries
-- name    : DynApproxIdx.Main.factorial_two_sided_range_queries
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:51:09.501042+00:00
-- url     : https://prove2.me/theorems/fe8a8357-4c06-5465-ae37-fcfe18ddc38f
-- title:
--   Factorial bound on concrete two-sided range-reporting calls
-- statement:
--   The actual rectangle job list enumerates exactly all pairs of one-sided windows on every complementary error-budget plane, for edit or Hamming queries. Its length, counted with multiplicity and multiplied by k!, is at most 216^k L^k whenever L bounds k and both binary dictionary ranks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Corollary 6.10, two-sided nesting query time.

import Definitions.hex_01.hex_a3.Def_DynApproxIdx_Main_TwoSidedRangeJobs

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.TerminalPairs DynApproxIdx.Main.TwoSidedRangeJobs DynApproxIdx.Main.ErrataRankCharge

theorem factorial_two_sided_range_queries (substitutions : Bool) (k m : ℕ) (p q : Word) (xs ys : List Entry) (L : ℕ)
    (hk : k≤L) (hx : rank xs.length ≤ L) (hy : rank ys.length ≤ L) :
    (∀ i a b, (i,a,b)∈rectangles substitutions k m p q xs ys ↔
      i≤k ∧ a∈axis substitutions i m xs p ∧ b∈axis substitutions (k-i) m ys q) ∧
    (rectangles substitutions k m p q xs ys).length * k.factorial ≤ 216^k * L^k := by sorry
end DynApproxIdx.Main
