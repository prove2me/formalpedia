-- Prove2me | Theorems.hex_fe.hex_60.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_decomp
-- name    : Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg.decomp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:37:23.083328+00:00
-- url     : https://prove2.me/theorems/fe60f6a6-de07-5c13-a02f-995127886a21
-- title:
--   Alg: decomp
-- statement:
--   The Alg construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NOfibAlg.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NOfibAlg.lean#L69-L71

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibCut
import Definitions.hex_1a.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAlg
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_59.hex_95.Thm_Formalism_MainNotions_LocalModelPeriodLattices_decomp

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg.decomp (y : (VS D).V) :
    y = ∑ d, (VS D).hT (X.fY d) y • X.eX d + ∑ d, (VS D).hT (X.eX d) y • X.fY d + pW X y := by sorry
