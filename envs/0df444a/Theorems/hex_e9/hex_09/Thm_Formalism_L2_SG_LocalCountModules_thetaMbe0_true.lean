-- Prove2me | Theorems.hex_e9.hex_09.Thm_Formalism_L2_SG_LocalCountModules_thetaMbe0_true
-- name    : Formalism.L2.SG.LocalCountModules.thetaMbe0_true
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:27:59.274589+00:00
-- url     : https://prove2.me/theorems/e9096287-ae72-51c4-8830-e71f08e82d06
-- title:
--   Local Count Modules: theta Mbe0 true
-- statement:
--   The Local Count Modules construction uses the theta Mbe0 true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/LocalCountConclusions/ThetaMbe0True.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/LocalCountConclusions/ThetaMbe0True.lean#L8-L9

import Mathlib
import Definitions.hex_d2.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ThetaMbe0GOfSplit
import Definitions.hex_7b.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_StepSplitHolds
import Definitions.hex_b3.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocalCountConclusions_ThetaMbe0True
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules
open ValuativeRel

theorem Formalism.L2.SG.LocalCountModules.thetaMbe0_true {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Formalism.MainNotions.S.Loc.Model F E) (r n : ℕ) : Formalism.L2.SG.LocalCountModules.LocCntCommon.ThetaMbe0 M r n true := by sorry
