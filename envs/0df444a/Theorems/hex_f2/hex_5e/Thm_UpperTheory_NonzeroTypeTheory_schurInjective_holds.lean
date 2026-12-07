-- Prove2me | Theorems.hex_f2.hex_5e.Thm_UpperTheory_NonzeroTypeTheory_schurInjective_holds
-- name    : UpperTheory.NonzeroTypeTheory.schurInjective_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:25.356274+00:00
-- url     : https://prove2.me/theorems/f25e3bc0-e9bc-57e9-8aa3-5370ba363a4a
-- title:
--   Nonzero Type Theory: schur Injective holds
-- statement:
--   The Nonzero Type Theory construction uses the schur Injective holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/SchurKernelSubmodule.lean#L19-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/SchurKernelSubmodule.lean#L19-L34

import Definitions.hex_33.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SmoothRepIrreducibleSubcontainingVector
import Definitions.hex_c4.hex_1c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SchurKernelSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.NonzeroTypeTheory
open SchurKernelSubmodule

theorem UpperTheory.NonzeroTypeTheory.schurInjective_holds : SchurInjectiveFromIrreducible := by sorry
