-- Prove2me | Theorems.hex_f1.hex_b6.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_om__mem_d7c7ecb5d1bb
-- name    : P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_om__mem_d7c7ecb5d1bb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:34:59.538272+00:00
-- url     : https://prove2.me/theorems/f1b6dc82-6d9a-4bc8-ae48-cdd8be0f9a2c
-- title:
--   P2 M Formalism L2 SG Local Count Modules Loc Cnt Common om  mem d7c7ecb5d1bb: P2 M Formalism L2 SG Local Count Modules Loc Cnt Common om  mem d7c7ecb5d1bb
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Loc Cnt Common om  mem d7c7ecb5d1bb construction uses the P2 M Formalism L2 SG Local Count Modules Loc Cnt Common om  mem d7c7ecb5d1bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/GraphTransport.lean#L73-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/GraphTransport.lean#L73-L89

import Definitions.hex_6c.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemPerpSpanIff
import Definitions.hex_1a.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_GraphTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}

theorem P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_om__mem_d7c7ecb5d1bb (f f' : Fin (r + 1) → V) : H.om' f f' ∈ H.perp (H.X f) := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«LocCntCommon».«om'_mem» := P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_om__mem_d7c7ecb5d1bb
