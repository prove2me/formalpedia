-- Prove2me | Theorems.hex_f9.hex_53.Thm_BN_configIdxEquiv_idxZ0
-- name    : BN.configIdxEquiv_idxZ0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:11:18.629985+00:00
-- url     : https://prove2.me/theorems/f953c652-9b2d-5c01-b428-4fbcbe116a86
-- title:
--   BN: config Idx Equiv idx Z0
-- statement:
--   The BN construction uses the config Idx Equiv idx Z0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1237-L1238
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1237-L1238

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.configIdxEquiv_idxZ0 : configIdxEquiv k p (idxZ0 : ConfigIdx k p) = Sum.inl none := by sorry
