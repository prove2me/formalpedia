-- Prove2me | Theorems.hex_fa.hex_50.Thm_Formalism_MainNotions_Inhab_bsC_val_eq
-- name    : Formalism.MainNotions.Inhab.bsC_val_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:12.867151+00:00
-- url     : https://prove2.me/theorems/fa50cc2b-9093-5f07-a8af-8ce8724c2cbf
-- title:
--   Inhab: bs C val eq
-- statement:
--   The Inhab construction uses the bs C val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L84-L86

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

theorem Formalism.MainNotions.Inhab.bsC_val_eq {N N' : ℕ} [NeZero N] [NeZero N'] (hN : N = N') (h t : ZMod N) (h' t' : ZMod N')
    (hh : h.val = h'.val) (ht : t.val = t'.val) : (bsC h t).val = (bsC h' t').val := by sorry
