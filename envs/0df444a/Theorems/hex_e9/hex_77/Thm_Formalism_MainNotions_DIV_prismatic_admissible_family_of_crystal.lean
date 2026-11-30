-- Prove2me | Theorems.hex_e9.hex_77.Thm_Formalism_MainNotions_DIV_prismatic_admissible_family_of_crystal
-- name    : Formalism.MainNotions.DIV.prismatic_admissible_family_of_crystal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:19:37.227125+00:00
-- url     : https://prove2.me/theorems/e977f603-d67a-5bf9-a5f5-225ee072b22f
-- title:
--   DIV: prismatic admissible family of crystal
-- statement:
--   The DIV construction uses the prismatic admissible family of crystal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L230-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L230-L235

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Y : sizeConstantAtParamsWeight.LocF Fm)
  (XF : IntegralModelsLocalData.ProvF Fm) (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (XF x hx i).P))

theorem Formalism.MainNotions.DIV.prismatic_admissible_family_of_crystal (a : IntegralModelsLocalData.AdmFx Fm XF) (h : IntegralModelsLocalData.familyPoincareExtensionAndPointBounds Fm XF) (lv : BoundaryLocalHypothesesAlongFamily Fm XF YF) :
    BoundaryLocalData.AdmFx Fm (fun x hx i => (XF x hx i).P) YF := by sorry
