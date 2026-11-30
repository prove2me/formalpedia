-- Prove2me | Theorems.hex_e5.hex_68.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_zzPlus_conj
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.firstProj_zzPlus_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:53:43.886442+00:00
-- url     : https://prove2.me/theorems/e568e107-9472-5a08-82cd-5dd4bcafe8ef
-- title:
--   Theta Mbe0 GWork: first Proj zz Plus conj
-- statement:
--   The Theta Mbe0 GWork construction uses the first Proj zz Plus conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/SecondProjConjEqFirstProj.lean#L115-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/SecondProjConjEqFirstProj.lean#L115-L121

import Definitions.hex_6b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ZzMinusSecondProjTranspose
import Definitions.hex_8d.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_ExistsUnitShift
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_SecondProjConjEqFirstProj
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.firstProj_zzPlus_conj (hs : M.split = some g) (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : F)
    (a b : Fin (r + 1)) :
    ph1 g (HermSp.ZZplusOf M (Zh.map M.L.cj) T T' a b) =
      ph2 g (Zh a b) / (g.q : F) - cor r a b (-T / (g.q : F)) := by sorry
