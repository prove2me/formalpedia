-- Prove2me | Theorems.hex_ee.hex_7a.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_span_mtSub
-- name    : Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_mtSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:32:43.543184+00:00
-- url     : https://prove2.me/theorems/ee7af365-c337-5cbd-a8f9-bd784990e83d
-- title:
--   Lattice Finiteness Free: span mt Sub
-- statement:
--   The Lattice Finiteness Free construction uses the span mt Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/IsLocalizedOfSpan.lean#L115-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/IsLocalizedOfSpan.lean#L115-L129

import Definitions.hex_9e.hex_1b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_JMtInjective
import Definitions.hex_8e.hex_d4.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IsLocalizedOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Module
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.LatticeFinitenessFree
open Formalism.L2.Fam.NPC
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {B : LocBase0 H what₂}
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_mtSub (hC : PartCompl B) (i : LocT B) :
    Submodule.span (FractionRing (OOf B i)) ((MtSub B hC i : Submodule (OOf B i) (partOf B i)) : Set (partOf B i)) = ⊤ := by sorry
