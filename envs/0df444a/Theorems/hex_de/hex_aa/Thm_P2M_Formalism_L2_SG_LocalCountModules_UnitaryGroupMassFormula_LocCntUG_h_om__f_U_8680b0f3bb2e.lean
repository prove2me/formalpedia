-- Prove2me | Theorems.hex_de.hex_aa.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_h_om__f_U_8680b0f3bb2e
-- name    : P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_h_om__f_U_8680b0f3bb2e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:06:41.221466+00:00
-- url     : https://prove2.me/theorems/deaa719c-fafc-56b4-a1ff-e1842d4ec844
-- title:
--   P2 M Formalism L2 SG Local Count Modules Unitary Group Mass Formula Loc Cnt UG h om  f U 8680b0f3bb2e: P2 M Formalism L2 SG Local Count Modules Unitary Group Mass Formula Loc Cnt UG h om  f U 8680b0f3
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Unitary Group Mass Formula Loc Cnt UG h om  f U 8680b0f3bb2e construction uses the P2 M Formalism L2 SG Local Count Modules Unitary Group Mass Formula Loc Cnt UG h om  f U 8680b0f3bb2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/DecompU.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/DecompU.lean#L14-L30

import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Definitions.hex_11.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_DecompU
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}

theorem P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_h_om__f_U_8680b0f3bb2e (f f' : Fin (r + 1) → V) (T' : F) (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T') (b : Fin (r + 1)) :
    H.h (H.om' f f') (f' b) = if b = Fin.last r then -algebraMap F E T' * H.Dl f f' r else 0 := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«UnitaryGroupMassFormula».«LocCntUG».«h_om'_f'U» := P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_h_om__f_U_8680b0f3bb2e
