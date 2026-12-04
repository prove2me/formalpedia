-- Prove2me | Theorems.hex_e9.hex_63.Thm_P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__1_apply_8bc000c67bb7
-- name    : P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__1_apply_8bc000c67bb7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:10:40.411184+00:00
-- url     : https://prove2.me/theorems/e963d637-7271-58bd-b9bf-66c5c2b0a3f9
-- title:
--   P2 M Formalism L2 SG Pf Coef Split Coefficient Components  1 apply 8bc000c67bb7: P2 M Formalism L2 SG Pf Coef Split Coefficient Components  1 apply 8bc000c67bb7
-- statement:
--   The P2 M Formalism L2 SG Pf Coef Split Coefficient Components  1 apply 8bc000c67bb7 construction uses the P2 M Formalism L2 SG Pf Coef Split Coefficient Components  1 apply 8bc000c67bb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/UnipotentMatrixMapSecondComponent.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/UnipotentMatrixMapSecondComponent.lean#L49-L49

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

theorem P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__1_apply_8bc000c67bb7 (x : E) : π1 M g x = (g.e x).1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«Coef».«SplitCoefficientComponents».«π1_apply» := P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__1_apply_8bc000c67bb7
