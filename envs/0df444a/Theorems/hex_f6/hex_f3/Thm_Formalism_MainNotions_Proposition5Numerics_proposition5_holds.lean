-- Prove2me | Theorems.hex_f6.hex_f3.Thm_Formalism_MainNotions_Proposition5Numerics_proposition5_holds
-- name    : Formalism.MainNotions.Proposition5Numerics.proposition5_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:05:48.022917+00:00
-- url     : https://prove2.me/theorems/f6f3af15-f8ca-5f17-bb24-743bc6541c36
-- title:
--   Proposition5 Numerics: proposition5 holds
-- statement:
--   The Proposition5 Numerics construction uses the proposition5 holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport.lean#L13-L14

import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
import Definitions.hex_2e.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_GramExponentArithmetic
import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Definitions.hex_c8.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembFinal
import Definitions.hex_c9.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.TestSideWords

theorem Formalism.MainNotions.Proposition5Numerics.proposition5_holds (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : Proposition5Gram D CLa Ck Crk Cdeg 26 2 24 60 := by sorry
