-- Prove2me | Theorems.hex_f4.hex_ae.Thm_Formalism_L2_SG_Pf_Cnt_R3_v4
-- name    : Formalism.L2.SG.Pf.Cnt.R3.v4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:49:55.67215+00:00
-- url     : https://prove2.me/theorems/f4aec7c1-13fa-58bc-a9ce-5d13fa6d6011
-- title:
--   R3: v4
-- statement:
--   The R3 construction uses the v4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CoeffOfSpan.lean#L117-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CoeffOfSpan.lean#L117-L129

import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_34.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CoeffOfSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {F' : LFlag (VS D) D.R.rS T'}
variable (hw : LinearIndependent D.host.E (Sum.elim F0.fvec F'.fl.fvec))
include hw

theorem Formalism.L2.SG.Pf.Cnt.R3.v4 {c : D.host.E} {x : (VS D).V} (hv : c • F'.fl.z - x ∈ UUS D F0 F') (hx : x ∈ F'.fl.X) :
    ∃ o : 𝓞 D.host.E, algebraMap (𝓞 D.host.E) D.host.E o = c := by sorry
