-- Prove2me | Theorems.hex_e7.hex_2c.Thm_NudgeCongestion_theorem_B_1
-- name    : NudgeCongestion.theorem_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:15.870656+00:00
-- url     : https://prove2.me/theorems/e72cd116-5525-53b7-bd19-e129c1593e07
-- title:
--   Theorem B.1 — concavity maximizes coverage
-- statement:
--   Let $u \ge 0$ be increasing and strictly discretely concave. A feasible allocation $X$ (for $Z, C$) is an optimum of $\mathrm{CNA}(C, u)$ if and only if it has prefix-maximal coverage among the allocations feasible for $Z, C$.
--
--   Differences from the source:
--   - encoding: capacity vectors C ∈ ℕ^P and binary matrices Z, X → C : J → ℕ read only at programs of P; Z, X as finite sets of their 1-entries (pairs (i, j)); reason: every definition ignores coordinates outside P and X ⊆ Z forces zero load there, so the instances coincide
--   - reading: 'X is an optimum of CNA(C, u) ⟺ it has prefix-maximal coverage' for an unspecified X → X is assumed feasible for Z, C; reason: an optimum is feasible and Definition 9 compares among feasible allocations; an infeasible X (e.g. X = Z with small C) could be prefix-maximal without being an optimum
-- source:
--   arXiv:2610.08275v1, Theorem B.1, p. 31 (PDF 32)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_be.hex_c3.Def_NudgeCongestion_Cov

namespace NudgeCongestion

/-- Theorem B.1 (arXiv:2610.08275v1, p. 31).  Let `u` be increasing and strictly discretely
concave.  A feasible allocation `X` (for `Z, C`) is an optimum of `CNA(C, u)` if and only if it
has prefix-maximal coverage. -/
theorem theorem_B_1 {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ) (X : Finset (S × J))
    (hu : IsCNAUtility u) (hX : IsFeasible Z C X) :
    IsCNAOpt Z C u X ↔ PrefixMaximal Z C X := by sorry

end NudgeCongestion
