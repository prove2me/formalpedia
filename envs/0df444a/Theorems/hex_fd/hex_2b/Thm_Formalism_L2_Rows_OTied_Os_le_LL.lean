-- Prove2me | Theorems.hex_fd.hex_2b.Thm_Formalism_L2_Rows_OTied_Os_le_LL
-- name    : Formalism.L2.Rows.OTied.Os_le_LL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:15:01.559594+00:00
-- url     : https://prove2.me/theorems/fd2b802d-f831-5683-8f90-502946fd2e08
-- title:
--   OTied: Os le LL
-- statement:
--   The OTied construction uses the Os le LL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean#L40-L44

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.Host
open Formalism.L2.Rows.OTied
variable {D : D7} {T : HostTied D} {C : CharFrame D} (X : OTied D T C)

theorem Formalism.L2.Rows.OTied.Os_le_LL (x : Qb) (hx : x ∈ OsQ (KsQ D T C X.pieces)) : x ∈ T.LLQ := by sorry
