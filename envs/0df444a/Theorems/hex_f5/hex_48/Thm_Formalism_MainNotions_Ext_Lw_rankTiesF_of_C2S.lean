-- Prove2me | Theorems.hex_f5.hex_48.Thm_Formalism_MainNotions_Ext_Lw_rankTiesF_of_C2S
-- name    : Formalism.MainNotions.Ext.Lw.rankTiesF_of_C2S
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T20:44:13.102374+00:00
-- url     : https://prove2.me/theorems/f5489d96-9e97-53a7-bdb7-8d0e06b60241
-- title:
--   Lw: rank Ties F of C2 S
-- statement:
--   The Lw construction uses the rank Ties F of C2 S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/ClosedRankTiesFC2S.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/ClosedRankTiesFC2S.lean#L11-L18

import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_eb.hex_f3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ClosedRankTiesFC2S
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.Lw
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.Forms Formalism.BasicNotions
open scoped TensorProduct

theorem Formalism.MainNotions.Ext.Lw.rankTiesF_of_C2S {eps : ℝ} (Fm : FamP eps) (h : Formalism.L2.LinkedFamiliesLevelClass Fm) : RankTiesF Fm := by sorry
