-- Prove2me | Theorems.hex_e0.hex_33.Thm_PluralismPairwise_Main_lemma_B_3
-- name    : PluralismPairwise.Main.lemma_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:22.797499+00:00
-- url     : https://prove2.me/theorems/e0338788-30fc-5a61-a3f0-4af4a7f7f5b9
-- title:
--   Lemma B.3 — perfectly inseparable evidence is directionally equal
-- statement:
--   At any query where priority $j$ is perfectly inseparable, every permutation-invariant rule aggregator assigns the same aggregate value to its forward and reverse projection-gap profiles.
--
--   Differences from the source: none.
-- source:
--   arXiv:2607.02672v2, Lemma B.3, p. 44 (PDF 45)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Lemma B.3, p. 44 (PDF 45). -/
theorem lemma_B_3 {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*} [∀ x, Fintype (Y x)]
    {I : Type*} [Fintype I] (phi : RuleAggregator (Rule X Y)) (hperm : PermutationInvariant phi)
    (M : PriorityModel I (Rule X Y)) (hmodel : IsPriorityModel M) (hnorm : IsNormalized M)
    (j : I) (q : Query X Y)
    (hinsep : PerfectlyInseparableAt M j q) :
    phi (fun F => gap M j F q) = phi (fun F => gap M j F q.swap) := by sorry

end PluralismPairwise.Main
