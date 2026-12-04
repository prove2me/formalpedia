-- Prove2me | Theorems.hex_e0.hex_43.Thm_P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__2_apply_c144e3b8a579
-- name    : P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__2_apply_c144e3b8a579
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:10:43.036653+00:00
-- url     : https://prove2.me/theorems/e043a206-6795-5fb2-9ba9-0ea4f7e1e44c
-- title:
--   P2 M Formalism L2 SG Pf Coef Split Coefficient Components  2 apply c144e3b8a579: P2 M Formalism L2 SG Pf Coef Split Coefficient Components  2 apply c144e3b8a579
-- statement:
--   The P2 M Formalism L2 SG Pf Coef Split Coefficient Components  2 apply c144e3b8a579 construction uses the P2 M Formalism L2 SG Pf Coef Split Coefficient Components  2 apply c144e3b8a579 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/UnipotentMatrixMapSecondComponent.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/UnipotentMatrixMapSecondComponent.lean#L50-L50

import Mathlib
import Definitions.hex_f0.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CornerRight
import Definitions.hex_08.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CompOfMemR
import Definitions.hex_ad.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentMatrixMapSecondComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  (M : Formalism.MainNotions.S.Loc.Model F E) (g : Formalism.MainNotions.S.Loc.SplitG M.L)

theorem P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__2_apply_c144e3b8a579 (x : E) : π2 M g x = (g.e x).2 := by sorry

alias «Formalism».«L2».«SG».«Pf».«Coef».«SplitCoefficientComponents».«π2_apply» := P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__2_apply_c144e3b8a579
