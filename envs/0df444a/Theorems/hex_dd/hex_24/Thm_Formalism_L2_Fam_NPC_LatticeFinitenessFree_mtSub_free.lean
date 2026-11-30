-- Prove2me | Theorems.hex_dd.hex_24.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_mtSub_free
-- name    : Formalism.L2.Fam.NPC.LatticeFinitenessFree.mtSub_free
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:22:01.949736+00:00
-- url     : https://prove2.me/theorems/dd24ad50-eb0e-545f-b58e-ef27c39df982
-- title:
--   Lattice Finiteness Free: mt Sub free
-- statement:
--   The Lattice Finiteness Free construction uses the mt Sub free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/JMtInjective.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/JMtInjective.lean#L61-L71

import Definitions.hex_c9.hex_c5.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdStd
import Definitions.hex_51.hex_fe.Def_Formalism_LocalToGlobal_NumberFieldFamilies_GamCSpec
import Definitions.hex_9e.hex_1b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_JMtInjective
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
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)
variable {B}

theorem Formalism.L2.Fam.NPC.LatticeFinitenessFree.mtSub_free (hC : PartCompl B) (i : LocT B) : Module.Free (OOf B i) (MtSub B hC i) := by sorry
