-- Prove2me | Theorems.hex_e1.hex_4b.Thm_RamanujanLostNotebook_PartI_theorem_13_5_1_analytic
-- name    : RamanujanLostNotebook.PartI.theorem_13_5_1_analytic
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:48.583864+00:00
-- url     : https://prove2.me/theorems/e14bd34d-0a1c-48e6-a30c-4f46f3309c63
-- title:
--   Analyticity of each recursive coefficient
-- statement:
--   Each y_i, i≥1, is analytic on the open complex unit disk. Differs from the printed source: q-powers are combined termwise before evaluation, giving the removable extension at q=0. This is our representation of the printed analytic object; multiplying totalized Laurent tsums separately would give the wrong q=0 value. Independent pre-compile audit confirmation: the first four direct coefficients differ from independent recursion by at most 2.23e-86,4.85e-65,5.84e-82 at q=.3+.4i,-.6,.55i, with finite edge values at q=0. The p.291 extension convention is retained; these checks do not prove analyticity.
--
--   **Discrepancy from the printed source.** Differs from the printed source: q-powers are combined termwise before evaluation, giving the removable extension at q=0. This is our representation of the printed analytic object; multiplying totalized Laurent tsums separately would give the wrong q=0 value. Independent pre-compile audit confirmation: the first four direct coefficients differ from independent recursion by at most 2.23e-86,4.85e-65,5.84e-82 at q=.3+.4i,-.6,.55i, with finite edge values at q=0. The p.291 extension convention is retained; these checks do not prove analyticity.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.5.1, p. 291.

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem theorem_13_5_1_analytic (i : ℕ) (hi : 0 < i) :
    AnalyticOnNhd ℂ (fun q : ℂ => ch13Y q i) (Metric.ball 0 1) := by sorry
end RamanujanLostNotebook.PartI
