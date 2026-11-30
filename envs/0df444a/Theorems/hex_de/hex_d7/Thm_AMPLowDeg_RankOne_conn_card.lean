-- Prove2me | Theorems.hex_de.hex_d7.Thm_AMPLowDeg_RankOne_conn_card
-- name    : AMPLowDeg.RankOne.conn_card
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:38.804117+00:00
-- url     : https://prove2.me/theorems/ded7a948-78f5-53ed-bb1b-da6bdeb4e1f7
-- title:
--   A connected multigraph has at most one more vertex than edges
-- statement:
--   If $\alpha\neq0$ is a connected multigraph on $[n]$ then $|V(\alpha)|\le|\alpha|+1$, i.e. its excess $\tau(\alpha)=|\alpha|-|V(\alpha)|+1$ is nonnegative.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, definitions of excess and of the classes T, J, p. 8

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem conn_card (n : ℕ) (α : Edge n → ℕ) (hα : α ≠ 0) (hc : IsConnected α) :
    (vertexSet α).card ≤ absIdx α + 1 := by sorry

end AMPLowDeg.RankOne
