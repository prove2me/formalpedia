-- Prove2me | Theorems.hex_e3.hex_c6.Thm_P2M_Formalism_BasicNotions_Examples__Ur_mem_max_50fcbf5845d8
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_mem_max_50fcbf5845d8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:17:13.437361+00:00
-- url     : https://prove2.me/theorems/e3c648f6-28e6-4292-8ea6-0e846b399ec2
-- title:
--   P2 M Formalism Basic Notions Examples  Ur mem max 50fcbf5845d8: P2 M Formalism Basic Notions Examples  Ur mem max 50fcbf5845d8
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur mem max 50fcbf5845d8 construction uses the P2 M Formalism Basic Notions Examples  Ur mem max 50fcbf5845d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L44-L46

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)

theorem P2M_Formalism_BasicNotions_Examples__Ur_mem_max_50fcbf5845d8 (a : ball M) : a ∈ maximalIdeal (ball M) ↔ ‖(a : C)‖ < 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«mem_max» := P2M_Formalism_BasicNotions_Examples__Ur_mem_max_50fcbf5845d8
