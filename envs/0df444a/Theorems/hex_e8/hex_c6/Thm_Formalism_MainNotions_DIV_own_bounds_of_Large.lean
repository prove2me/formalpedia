-- Prove2me | Theorems.hex_e8.hex_c6.Thm_Formalism_MainNotions_DIV_own_bounds_of_Large
-- name    : Formalism.MainNotions.DIV.own_bounds_of_Large
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:21:25.513579+00:00
-- url     : https://prove2.me/theorems/e8c6f053-a1ec-572d-9abc-d655ab322f81
-- title:
--   DIV: own bounds of Large
-- statement:
--   The DIV construction uses the own bounds of Large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L1813-L1817
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L1813-L1817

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

theorem Formalism.MainNotions.DIV.own_bounds_of_Large {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (K : Formalism.MainNotions.TransportedAlt) (CH : ℝ) (h : Fm.Large K CH)
    (hpre : 10 ^ 3 ≤ K.pre) (hlast : ∀ l : List ℝ, l.getD 0 0 ≤ K.last l) : 10 ^ 3 ≤ Fm.CP ∧ Fm.Ct ≤ Fm.Cb := by sorry
