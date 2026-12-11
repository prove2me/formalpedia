-- Prove2me | Theorems.hex_fa.hex_89.Thm_Ilic2026_star_remark
-- name    : Ilic2026.star_remark
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:01:05.339367+00:00
-- url     : https://prove2.me/theorems/fa89613f-3c73-5447-8550-1a1bec5c2241
-- title:
--   Remark 2.2: $R(K_{1,3})=\sqrt3>\frac32=R(L(K_{1,3}))$
-- statement:
--   For the star $K_{1,3}$: $R(K_{1,3})=\sqrt3$, $R(L(K_{1,3}))=3/2$, and $3/2<\sqrt3$, so the hypothesis $\delta\ge2$ in Theorem 1.4 cannot be dropped.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Remark 2.2

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem star_remark :
    randic (SimpleGraph.starGraph (0 : Fin 4)) = Real.sqrt 3 ∧
      randic (SimpleGraph.starGraph (0 : Fin 4)).lineGraph = 3 / 2 ∧ (3 / 2 : ℝ) < Real.sqrt 3 := by sorry

end Ilic2026
