-- Prove2me | Theorems.hex_e5.hex_cb.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_scPhi_coe
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.scPhi_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:55:24.444964+00:00
-- url     : https://prove2.me/theorems/e5cba539-6ba9-5b89-8741-f91289480908
-- title:
--   Theta Mbe0 GWork: sc Phi coe
-- statement:
--   The Theta Mbe0 GWork construction uses the sc Phi coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/VecMulScCInr.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/VecMulScCInr.lean#L72-L75

import Definitions.hex_00.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_FGInvariant
import Definitions.hex_31.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_VecMulScCInr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) (qi : E) {r : ℕ}
variable {O cj qi} {T T' α : E}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.scPhi_coe (h : ScHyp O cj qi T T' α) (Y : Ix r → O) (j : Ix r) :
    ((scPhi (r := r) h Y j : O) : E) = Matrix.vecMul (fun i => (Y i : E)) ((scC r α ((α - 1) * qi)).map cj) j := by sorry
