-- Prove2me | Theorems.hex_ea.hex_38.Thm_Formalism_L2_SG_Pf_FibQ_cq_neg
-- name    : Formalism.L2.SG.Pf.FibQ.cq_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:37:21.637057+00:00
-- url     : https://prove2.me/theorems/ea383915-b624-551d-91f2-97638520051a
-- title:
--   Fib Q: cq neg
-- statement:
--   The Fib Q construction uses the cq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntMTranspose.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntMTranspose.lean#L45-L47

import Mathlib
import Definitions.hex_63.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemROf
import Definitions.hex_2f.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntMTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibQ
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups PI.PairValDefs PI.NRCW IsDedekindDomain
  Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : LocDat D) (p : PlF D) (g : Formalism.MainNotions.S.Loc.SplitG (Z.M p).L)

theorem Formalism.L2.SG.Pf.FibQ.cq_neg {X : Formalism.L2.SG.LsDatumB.MatP D p} (hX : Cq Z p g X) : Cq Z p g (-X) := by sorry
