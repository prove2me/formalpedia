-- Prove2me | Theorems.hex_ee.hex_c5.Thm_BN_sum_configIdx_extend
-- name    : BN.sum_configIdx_extend
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:49:26.959789+00:00
-- url     : https://prove2.me/theorems/eec582f2-5940-5b09-8699-e3cdbf7b6515
-- title:
--   BN: sum config Idx extend
-- statement:
--   The BN construction uses the sum config Idx extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L265-L272
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L265-L272

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.sum_configIdx_extend (f : ConfigIdx k (p + 1) → ℝ) :
    ∑ α : ConfigIdx k (p + 1), f α =
      ∑ α : ConfigIdx k p, f (configIdxEmbed α) +
        f (idxY (Fin.last p)) := by sorry
