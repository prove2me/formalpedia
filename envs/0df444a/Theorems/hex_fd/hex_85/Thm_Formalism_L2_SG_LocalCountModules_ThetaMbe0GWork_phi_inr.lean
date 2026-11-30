-- Prove2me | Theorems.hex_fd.hex_85.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_phi_inr
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.phi_inr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:44:19.148359+00:00
-- url     : https://prove2.me/theorems/fd8519c3-6065-5bb6-9436-4f399cc95d2c
-- title:
--   Theta Mbe0 GWork: phi inr
-- statement:
--   The Theta Mbe0 GWork construction uses the phi inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/GamConIff.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/GamConIff.lean#L17-L20

import Definitions.hex_e7.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScPhiSymmApply
import Definitions.hex_d7.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_GamConIff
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
variable {E : Type} [CommRing E] {O : Subring E} {cj : E →+* E} {qi : E} {r : ℕ} {T T' α : E}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.phi_inr (h : ScHyp O cj qi T T' α) (Y : Ix r → O) (b : Fin (r + 1)) :
    ((scPhi h Y (Sum.inr b) : O) : E) = (Y (Sum.inr b) : E) * cj (if b = Fin.last r then α else 1) +
      (if b = Fin.last r then (Y (Sum.inl (Fin.last r)) : E) * cj ((α - 1) * qi) else 0) := by sorry
