-- Prove2me | Theorems.hex_f6.hex_e1.Thm_BN_configIdxEmbed_lt_idxY_last
-- name    : BN.configIdxEmbed_lt_idxY_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:42:49.148684+00:00
-- url     : https://prove2.me/theorems/f6e15113-e036-5d73-b37a-4bbe50125c5b
-- title:
--   BN: config Idx Embed lt idx Y last
-- statement:
--   The BN construction uses the config Idx Embed lt idx Y last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L170-L175
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L170-L175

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

theorem BN.configIdxEmbed_lt_idxY_last (α : ConfigIdx k p) :
    configIdxEmbed α < idxY (k := k) (Fin.last p) := by sorry
