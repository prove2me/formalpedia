-- Prove2me | Theorems.hex_fb.hex_9a.Thm_P2M_Formalism_L2_SG_Pf_FibQ_permSign_mul_self__f8a17101f879
-- name    : P2M_Formalism_L2_SG_Pf_FibQ_permSign_mul_self__f8a17101f879
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:21:58.501555+00:00
-- url     : https://prove2.me/theorems/fb9a220a-d34b-53e7-9a59-a66ce858b496
-- title:
--   P2 M Formalism L2 SG Pf Fib Q perm Sign mul self  f8a17101f879: P2 M Formalism L2 SG Pf Fib Q perm Sign mul self  f8a17101f879
-- statement:
--   The P2 M Formalism L2 SG Pf Fib Q perm Sign mul self  f8a17101f879 construction uses the P2 M Formalism L2 SG Pf Fib Q perm Sign mul self  f8a17101f879 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SgnConjIntUp.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SgnConjIntUp.lean#L19-L25

import Mathlib
import Definitions.hex_be.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrFacInvMul
import Definitions.hex_b5.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SgnConjIntUp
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibQ
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups PI.PairValDefs PI.NRCW IsDedekindDomain
  Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : LocDat D) (p : PlF D)

theorem P2M_Formalism_L2_SG_Pf_FibQ_permSign_mul_self__f8a17101f879 : Formalism.L2.SG.LsDatumB.sgnP (D := D) p * Formalism.L2.SG.LsDatumB.sgnP p = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«FibQ».«permSign_mul_self₂» := P2M_Formalism_L2_SG_Pf_FibQ_permSign_mul_self__f8a17101f879
