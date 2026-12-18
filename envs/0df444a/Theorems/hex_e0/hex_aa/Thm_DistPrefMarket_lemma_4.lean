-- Prove2me | Theorems.hex_e0.hex_aa.Thm_DistPrefMarket_lemma_4
-- name    : DistPrefMarket.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:32.70932+00:00
-- url     : https://prove2.me/theorems/e0aa49c8-ce26-53e2-a781-004d911b2ae2
-- title:
--   Lemma 4 — simultaneous basis exchange for a rank-one quotient
-- statement:
--   If $M^c$ is a rank-one quotient of $M^d$, then any bases $B^c,B^d$ with $B^c\setminus B^d$ nonempty admit elements $e^c,e^d$ whose simultaneous exchange leaves a basis of each respective matroid.
--
--   Differences from the source:
--   - generalization: the common finite ground set may be an explicit subset of a larger finite carrier; taking it to be the whole carrier recovers the source.
-- source:
--   arXiv:2602.08035v3, Lemma 4, p. 40, PDF 40

import Definitions.hex_35.hex_76.Def_DistPrefMarket_FiniteMatroid

namespace DistPrefMarket

/-- Lemma 4 (arXiv:2602.08035v3, p. 40): bases of a rank-one quotient pair admit a
simultaneous exchange preserving both basis conditions. -/
theorem lemma_4 {E : Type*} [Fintype E] [DecidableEq E] (Mc Md : FiniteMatroid E)
    (hquot : IsRankOneQuotient Mc Md) (Bc Bd : Finset E)
    (hc : IsBasis Mc Bc) (hd : IsBasis Md Bd) (hne : (Bc \ Bd).Nonempty) :
    ∃ ec ∈ Bc \ Bd, ∃ ed ∈ Bd \ Bc,
      IsBasis Mc (insert ed (Bc.erase ec)) ∧
      IsBasis Md (insert ec (Bd.erase ed)) := by sorry

end DistPrefMarket
