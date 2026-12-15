-- Prove2me | Theorems.hex_e6.hex_7f.Thm_QKD_GLLP_binEntropy2_strictMonoOn
-- name    : QKD.GLLP.binEntropy2_strictMonoOn
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:28:30.542485+00:00
-- url     : https://prove2.me/theorems/e67fd230-8b77-55d3-90c0-e8d85072a1b9
-- title:
--   Binary entropy in bits is strictly increasing on [0, 1/2]
-- statement:
--   The binary entropy in bits, $H_2(p) = -p\log_2 p - (1-p)\log_2(1-p)$, is strictly increasing on
--   $[0, \tfrac12]$:
--
--   $$0 \le x < y \le \tfrac12 \implies H_2(x) < H_2(y).$$
--
--   This is the strict form of the monotonicity that makes the entropy-gap equation
--   $H_2(\tfrac12 - f) + H_2(\delta) = 1$ have a unique solution $f$, and it is what converts a strict
--   increase of the slack parameter into a strict decrease of the entropy budget.
--
--   **Formalization Note** `binEntropy2` is the bit-valued binary entropy of the paper's definitions
--   (`Real.binEntropy` divided by `log 2`); the statement is `StrictMonoOn` on `Set.Icc 0 (1/2)`.
-- source:
--   Derived statements, proved here. Contribution to the mission on the security of QKD with imperfect devices (Gottesman, Lo, Lutkenhaus, Preskill, arXiv:quant-ph/0212066v3, p.11, Lemma 1 and (19)-(20)): the quantitative entropy-budget step behind the complementary-coin concentration bound, on the mission's own definitions.

import Mathlib
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

namespace QKD.GLLP

theorem binEntropy2_strictMonoOn : StrictMonoOn binEntropy2 (Set.Icc 0 (1 / 2 : ℝ)) := by sorry

end QKD.GLLP
