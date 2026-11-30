-- Prove2me | Theorems.hex_f7.hex_e6.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_span_latL
-- name    : Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_latL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:06.922396+00:00
-- url     : https://prove2.me/theorems/f7e678f6-8bbd-54b1-99d8-efebe4a5857b
-- title:
--   Lattice Finiteness Free: span lat L
-- statement:
--   The Lattice Finiteness Free construction uses the span lat L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/IsLocalizedOfSpan.lean#L105-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/IsLocalizedOfSpan.lean#L105-L111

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

theorem Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_latL (i : LocT B) : Submodule.span what₂.LL (latL B i) = ⊤ := by sorry
