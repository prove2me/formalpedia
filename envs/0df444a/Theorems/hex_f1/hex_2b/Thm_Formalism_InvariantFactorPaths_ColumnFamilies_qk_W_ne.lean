-- Prove2me | Theorems.hex_f1.hex_2b.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_qk_W_ne
-- name    : Formalism.InvariantFactorPaths.ColumnFamilies.qk_W_ne
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:51:29.275782+00:00
-- url     : https://prove2.me/theorems/f12b694f-8de4-4fcf-90a0-c3815f820db9
-- title:
--   Column Families: qk W ne
-- statement:
--   The Column Families construction uses the qk W ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/CntLam.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/CntLam.lean#L40-L44

import Definitions.hex_ea.hex_e7.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_CntSym
import Definitions.hex_ca.hex_5a.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QkDetExpand
import Definitions.hex_b4.hex_58.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_VandermondeRankEstimates_Branch
import Definitions.hex_ee.hex_95.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_VandermondeRankEstimates_WeylGT
import Definitions.hex_96.hex_52.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_CntLam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases (dGT)

theorem Formalism.InvariantFactorPaths.ColumnFamilies.qk_W_ne (n : ℕ) : vandermondeDenominator n ≠ 0 := by sorry
