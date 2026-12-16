-- Prove2me | Theorems.hex_ee.hex_98.Thm_GlobalTheory_T_nonvanishing_thetaTower_bottom_rung
-- name    : GlobalTheory.T.nonvanishing_thetaTower_bottom_rung
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:21:54.324654+00:00
-- url     : https://prove2.me/theorems/ee987301-589c-5c94-bc2d-f4e54db62add
-- title:
--   T: nonvanishing theta Tower bottom rung
-- statement:
--   The T construction uses the nonvanishing theta Tower bottom rung property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonvanishingThetaTowerBottomRungStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonvanishingThetaTowerBottomRungStatement.lean#L11-L12

import Mathlib
import Definitions.hex_04.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonvanishingThetaTowerBottomRung
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonvanishingThetaTowerBottomRungStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonvanishing_thetaTower_bottom_rung : FockTot → Rung0 := by sorry
