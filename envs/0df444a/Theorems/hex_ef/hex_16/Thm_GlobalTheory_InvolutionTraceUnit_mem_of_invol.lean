-- Prove2me | Theorems.hex_ef.hex_16.Thm_GlobalTheory_InvolutionTraceUnit_mem_of_invol
-- name    : GlobalTheory.InvolutionTraceUnit.mem_of_invol
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:30:40.411543+00:00
-- url     : https://prove2.me/theorems/ef16b12f-6846-5859-bbcc-68172bc32a53
-- title:
--   Involution Trace Unit: mem of invol
-- statement:
--   The Involution Trace Unit construction uses the mem of invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L65-L69

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_f1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InvolutionTraceUnit
open Polynomial IsLocalRing
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O]

theorem GlobalTheory.InvolutionTraceUnit.mem_of_invol (s : O →+* O) (hs : ∀ x, s (s x) = x) {a : O} (ha : a ∈ maximalIdeal O) :
    s a ∈ maximalIdeal O := by sorry
