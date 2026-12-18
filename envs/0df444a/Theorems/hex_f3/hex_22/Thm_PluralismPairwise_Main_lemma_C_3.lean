-- Prove2me | Theorems.hex_f3.hex_22.Thm_PluralismPairwise_Main_lemma_C_3
-- name    : PluralismPairwise.Main.lemma_C_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:11.978883+00:00
-- url     : https://prove2.me/theorems/f322c6ed-e92e-5a7b-8518-a4a4365fb395
-- title:
--   Lemma C.3 — worst-case utility range is one
-- statement:
--   For every positive feature dimension and every simplex weight vector, the supremum of the utility range over five-candidate inputs in $([0,1]^d)^5$ is $1$, and an input containing the all-one and all-zero feature vectors attains that value.
--
--   Differences from the source:
--   - generalization: the source states only the supremum equality → Lean also states that the value is attained; reason: the source proof explicitly constructs an attaining input, so the added clause strengthens without restricting the source claim
--   - encoding: the source's simplex notation presupposes a positive dimension → Lean binds $d\ge1$; reason: this excludes the undefined $\Delta^{-1}$ boundary
-- source:
--   arXiv:2607.02672v2, Lemma C.3, p. 55 (PDF 56)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Lemma C.3, p. 55 (PDF 56), including attainment. -/
theorem lemma_C_3 {d : ℕ} (hd : 1 ≤ d) (wstar : Fin d → ℝ)
    (hwstar : IsSimplex wstar) :
    sSup (Set.range (simulationRange wstar)) = 1 ∧
    ∃ x : SimulationInput d, simulationRange wstar x = 1 := by sorry

end PluralismPairwise.Main
