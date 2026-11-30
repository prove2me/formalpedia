-- Prove2me | Theorems.hex_df.hex_58.Thm_Formalism_L2_Fam_NPC_bjC_span
-- name    : Formalism.L2.Fam.NPC.bjC_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:05:56.404433+00:00
-- url     : https://prove2.me/theorems/df58f993-f261-5936-b230-4b59d8d4c99a
-- title:
--   NPC: bj C span
-- statement:
--   The NPC construction uses the bj C span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/NPartCNdTie.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/NPartCNdTie.lean#L26-L33

import Definitions.hex_51.hex_fe.Def_Formalism_LocalToGlobal_NumberFieldFamilies_GamCSpec
import Definitions.hex_dc.hex_e2.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Module Module.End Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)

theorem Formalism.L2.Fam.NPC.bjC_span (hI : OsInt B) (i : LocT B) :
    Submodule.span (OOf B i) (Set.range (bjC B hI i)) = ⊤ := by sorry
