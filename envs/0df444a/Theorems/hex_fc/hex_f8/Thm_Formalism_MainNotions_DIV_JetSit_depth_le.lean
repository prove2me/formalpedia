-- Prove2me | Theorems.hex_fc.hex_f8.Thm_Formalism_MainNotions_DIV_JetSit_depth_le
-- name    : Formalism.MainNotions.DIV.JetSit.depth_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:38.828575+00:00
-- url     : https://prove2.me/theorems/fcf8ded0-e7e0-59fd-a03b-ad3ff3f51b10
-- title:
--   Jet Sit: depth le
-- statement:
--   The Jet Sit construction uses the depth le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L39-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L39-L78

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
open Formalism.MainNotions.DIV.JetSit
variable {D : D7} {P : ModuliIntegralCharts.Prov D} {l q DF : ℕ} (S : JetSit D P l q DF)

theorem Formalism.MainNotions.DIV.JetSit.depth_le (hl : l.Prime) (h : ModuliIntegralCharts.LinkConditions D P) (a b : ℝ)
    (ha : IsLUB S.thetaNorms ((l : ℝ) ^ (-a))) (hb : IsLUB S.germNorms ((l : ℝ) ^ (-b))) :
    a ≤ b + (P.loc S.w l).cJ S.y q DF * (P.loc S.w l).phiCy S.y := by sorry
