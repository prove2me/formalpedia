-- Prove2me | Theorems.hex_e9.hex_f5.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_omB__o_1bcbd76bf325
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_omB__o_1bcbd76bf325
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:16.436138+00:00
-- url     : https://prove2.me/theorems/e9f56913-8a90-5ac0-94a9-0d6b69c9d000
-- title:
--   P2 M Formalism Main Notions Column Systems Pf om B  o 1bcbd76bf325: P2 M Formalism Main Notions Column Systems Pf om B  o 1bcbd76bf325
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf om B  o 1bcbd76bf325 construction uses the P2 M Formalism Main Notions Column Systems Pf om B  o 1bcbd76bf325 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Imports.lean#L56-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Imports.lean#L56-L80

import Definitions.hex_d4.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LevOfSymVar
import Definitions.hex_8d.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT))

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_omB__o_1bcbd76bf325 (b : SegBlock (segS X.TT j) X.m) (l0 : Fin (X.seg C0 CE1 CE2 j).t) :
    OmB X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) b (ωo C0 CE1 CE2 X j l0)
      (ωoL C0 CE1 CE2 X j l0) = b.o (uTop (X.seg C0 CE1 CE2 j) l0) := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«omB_ωo» := P2M_Formalism_MainNotions_ColumnSystems_Pf_omB__o_1bcbd76bf325
