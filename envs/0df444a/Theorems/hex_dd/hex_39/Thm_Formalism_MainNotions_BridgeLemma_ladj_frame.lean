-- Prove2me | Theorems.hex_dd.hex_39.Thm_Formalism_MainNotions_BridgeLemma_ladj_frame
-- name    : Formalism.MainNotions.BridgeLemma.ladj_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:01.193212+00:00
-- url     : https://prove2.me/theorems/dd39deba-a165-55d6-863a-63378dc5f5b3
-- title:
--   Bridge Lemma: ladj frame
-- statement:
--   The Bridge Lemma construction uses the ladj frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LadjFrame.lean#L41-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LadjFrame.lean#L41-L59

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
import Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)

theorem Formalism.MainNotions.BridgeLemma.ladj_frame (B : S.V →ₗ[E] S.V) (l : Fin S.rank) (y : S.V) :
    S.hT (S.frame l) (ladjOp S B y) = S.hT (B (S.frame l)) y := by sorry
