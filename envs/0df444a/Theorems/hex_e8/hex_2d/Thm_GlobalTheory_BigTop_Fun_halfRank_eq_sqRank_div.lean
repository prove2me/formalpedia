-- Prove2me | Theorems.hex_e8.hex_2d.Thm_GlobalTheory_BigTop_Fun_halfRank_eq_sqRank_div
-- name    : GlobalTheory.BigTop.Fun.halfRank_eq_sqRank_div
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:51:18.877563+00:00
-- url     : https://prove2.me/theorems/e82d43ef-2747-55bb-9f60-cd2820ce29ed
-- title:
--   Fun: half Rank eq sq Rank div
-- statement:
--   The Fun construction uses the half Rank eq sq Rank div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenominatorFittedIdentity.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenominatorFittedIdentity.lean#L15-L20

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_38.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FittedTiesBoundEventualStatement
import Definitions.hex_5f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenominatorFittedIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun

theorem GlobalTheory.BigTop.Fun.halfRank_eq_sqRank_div (D : D7) (ij : Sq D) :
    GlobalTheory.FunObj.SqNum.halfRank D ij.1 ij.2 = sqRank D ij / 2 := by sorry
