-- Prove2me | Theorems.hex_fb.hex_f7.Thm_Formalism_MainNotions_S_TieN_aTerm_irr
-- name    : Formalism.MainNotions.S.TieN.aTerm_irr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:09:21.671104+00:00
-- url     : https://prove2.me/theorems/fbf77d8f-38f5-57d3-be19-ce104c8ceefa
-- title:
--   Tie N: a Term irr
-- statement:
--   The Tie N construction uses the a Term irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrameFixingOrbitRelation.lean#L216-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrameFixingOrbitRelation.lean#L216-L218

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_25.hex_59.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameFixingOrbitRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.TieN
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.S.TieN.aTerm_irr {D : D7} {X : TermTie D} (hA : ATie D X) (hJ : JtIrr D X) (u u' : D.what₂.Word) (t : D.s.Term u u')
    (h : ¬ D.s.relevant t) : D.s.aTerm u u' t = 0 := by sorry
