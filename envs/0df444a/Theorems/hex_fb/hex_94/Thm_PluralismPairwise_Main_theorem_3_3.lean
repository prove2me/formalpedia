-- Prove2me | Theorems.hex_fb.hex_94.Thm_PluralismPairwise_Main_theorem_3_3
-- name    : PluralismPairwise.Main.theorem_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:28.350386+00:00
-- url     : https://prove2.me/theorems/fb942f38-0991-51d9-81ec-b34b1d9452e2
-- title:
--   Theorem 3.3 — removal of perfectly inseparable priorities (corrected: positive remaining weight)
-- statement:
--   Let $J$ be a nonempty finite set of perfectly inseparable priorities in a valid finite priority model with a permutation-invariant rule aggregator. If the total weight outside $J$ is positive, remove $J$ and renormalize every remaining weight by that total. For every link function, the original and reduced models are uniformly scale-free indistinguishable in both directions: one positive inverse temperature works simultaneously for all queries.
--
--   Differences from the source:
--   - correction: the source permits removal when the total remaining weight is zero → Lean requires $\sum_{j\notin J}\omega_j>0$; reason: the displayed renormalization otherwise divides by zero, and the source's optional null-model convention is not the displayed reduced model
--   - correction: the source's priority-level perfect inseparability includes $y=y'$ → Lean imposes it only on distinct-output queries; reason: the printed definition is unsatisfiable on degenerate queries and the theorem is automatic there
--   - reading: Definition 3.5 can be read as choosing a scale separately at each query → Lean uses one scale for all queries in each direction; reason: the theorem proof constructs one constant and the paper's explanatory sentence and later results use it uniformly
--   - encoding: the source writes $J\subseteq[m]$ → Lean represents $J$ as a finite set; reason: the priority type is finite and this changes no instance
-- source:
--   arXiv:2607.02672v2, Theorem 3.3, p. 18 (PDF 19)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Theorem 3.3, p. 18 (PDF 19), corrected by requiring
positive total weight outside the removed priorities. -/
theorem theorem_3_3 {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*} [∀ x, Fintype (Y x)]
    {I : Type*} [Fintype I] [DecidableEq I]
    (phi : RuleAggregator (Rule X Y)) (hperm : PermutationInvariant phi)
    (M : PriorityModel I (Rule X Y)) (hmodel : IsPriorityModel M) (hnorm : IsNormalized M)
    (J : Finset I) (hJ : J.Nonempty)
    (hinsep : ∀ j ∈ J, PerfectlyInseparablePriority M j)
    (hremain : 0 < remainingWeight M (↑J : Set I)) (h : LinkFunction) :
    ScaleFreeIndistinguishable h phi M (removePriorities M (↑J : Set I)) := by sorry

end PluralismPairwise.Main
