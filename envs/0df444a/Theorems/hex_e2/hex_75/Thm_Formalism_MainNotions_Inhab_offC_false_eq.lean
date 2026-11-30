-- Prove2me | Theorems.hex_e2.hex_75.Thm_Formalism_MainNotions_Inhab_offC_false_eq
-- name    : Formalism.MainNotions.Inhab.offC_false_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:44:09.72505+00:00
-- url     : https://prove2.me/theorems/e2751459-73af-53f2-85d2-0cdce11b4052
-- title:
--   Inhab: off C false eq
-- statement:
--   The Inhab construction uses the off C false eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L108-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L108-L121

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf

theorem Formalism.MainNotions.Inhab.offC_false_eq {D D' : D7} (hR : D.R = D'.R)
    (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val) (sc : Scale) (j : ℕ) (t : G.HH D) (t' : G.HH D')
    (ht : t.val = t'.val) : offC D sc j (false, t) = offC D' sc j (false, t') := by sorry
