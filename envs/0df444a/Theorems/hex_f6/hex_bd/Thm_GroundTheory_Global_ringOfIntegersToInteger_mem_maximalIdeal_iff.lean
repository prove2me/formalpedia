-- Prove2me | Theorems.hex_f6.hex_bd.Thm_GroundTheory_Global_ringOfIntegersToInteger_mem_maximalIdeal_iff
-- name    : GroundTheory.Global.ringOfIntegersToInteger_mem_maximalIdeal_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T01:01:32.643383+00:00
-- url     : https://prove2.me/theorems/f6bd16fa-c164-4741-ba44-d7ac4904057f
-- title:
--   Global: ring Of Integers To Integer mem maximal Ideal iff
-- statement:
--   The Global construction uses the ring Of Integers To Integer mem maximal Ideal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/CompletionAtPlace/Inertia.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/CompletionAtPlace/Inertia.lean#L23-L26

import Mathlib
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_fa.hex_1f.Def_GroundTheory_LocalFields_Ramification
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
  GroundTheory.LocalField
open scoped WithZero Pointwise
open GroundTheory GroundTheory.Global
variable {F : Type*} [Field F] [NumberField F] (u : HeightOneSpectrum (𝓞 F))

theorem GroundTheory.Global.ringOfIntegersToInteger_mem_maximalIdeal_iff (r : 𝓞 F) :
    ringOfIntegersToInteger u r ∈ 𝓂[u.adicCompletion F] ↔ r ∈ u.asIdeal := by sorry
