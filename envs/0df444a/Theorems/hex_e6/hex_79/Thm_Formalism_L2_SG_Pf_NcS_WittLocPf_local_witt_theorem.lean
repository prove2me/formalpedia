-- Prove2me | Theorems.hex_e6.hex_79.Thm_Formalism_L2_SG_Pf_NcS_WittLocPf_local_witt_theorem
-- name    : Formalism.L2.SG.Pf.NcS.WittLocPf.local_witt_theorem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:43:34.000217+00:00
-- url     : https://prove2.me/theorems/e679378a-8922-59cd-8b9a-9e3b2aabddec
-- title:
--   Witt Loc Pf: local witt theorem
-- statement:
--   The Witt Loc Pf construction uses the local witt theorem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSWittLoc.lean#L14-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSWittLoc.lean#L14-L66

import Mathlib
import Definitions.hex_ae.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSLocSB
import Definitions.hex_09.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSWSp
import Definitions.hex_91.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplSPf
import Definitions.hex_c6.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_HformSmulRight
import Definitions.hex_9f.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSWittLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.WittLocPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open scoped TensorProduct

theorem Formalism.L2.SG.Pf.NcS.WittLocPf.local_witt_theorem : Formalism.L2.SG.Pf.NcS.LocSBPf.WittLocT := by sorry
