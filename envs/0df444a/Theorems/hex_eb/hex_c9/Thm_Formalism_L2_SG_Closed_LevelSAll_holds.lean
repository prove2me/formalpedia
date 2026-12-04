-- Prove2me | Theorems.hex_eb.hex_c9.Thm_Formalism_L2_SG_Closed_LevelSAll_holds
-- name    : Formalism.L2.SG.Closed.LevelSAll_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:37:48.51412+00:00
-- url     : https://prove2.me/theorems/ebc9d36f-62d8-59ab-b902-e7335fa53e1f
-- title:
--   Closed: Level SAll holds
-- statement:
--   The Closed construction uses the Level SAll holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/VolumeNormalizedOne.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/VolumeNormalizedOne.lean#L18-L18

import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_3d.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VolSemiDirect
import Definitions.hex_0c.hex_97.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelKSplit
import Definitions.hex_ae.hex_3d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VolumeUnipotentOne
import Definitions.hex_2d.hex_62.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VolStabSW
import Definitions.hex_a0.hex_5e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SupportDatum
import Definitions.hex_4f.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocProdFormula
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_LocProdFormula
import Definitions.hex_6d.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiffGenLoc
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_71.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_VolumeNormalizedOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed

theorem Formalism.L2.SG.Closed.LevelSAll_holds : Formalism.L2.SG.Volumes.LevelSAll := by sorry
