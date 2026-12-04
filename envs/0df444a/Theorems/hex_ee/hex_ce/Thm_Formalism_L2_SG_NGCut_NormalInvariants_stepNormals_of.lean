-- Prove2me | Theorems.hex_ee.hex_ce.Thm_Formalism_L2_SG_NGCut_NormalInvariants_stepNormals_of
-- name    : Formalism.L2.SG.NGCut.NormalInvariants.stepNormals_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:47:42.445659+00:00
-- url     : https://prove2.me/theorems/eecebe2e-8d88-5638-93b2-1c6cf029bf43
-- title:
--   Normal Invariants: step Normals of
-- statement:
--   The Normal Invariants construction uses the step Normals of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NormalInvariants.lean#L127-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NormalInvariants.lean#L127-L218

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_f5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NormalInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalInvariants
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.NGCut.NormalInvariants.stepNormals_of (hA : NmlInv) (hB : NormCount) (hO : StepNormOne) : StepNormals := by sorry
