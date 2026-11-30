-- Prove2me | Theorems.hex_f3.hex_e5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InternalDirectSumCriteria_partsSum_iff_partsSumIn_top
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.partsSum_iff_partsSumIn_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:01:48.979982+00:00
-- url     : https://prove2.me/theorems/f3e58a77-697c-4a9e-ac27-0fd7cb28ad73
-- title:
--   Internal Direct Sum Criteria: parts Sum iff parts Sum In top
-- statement:
--   The Internal Direct Sum Criteria construction uses the parts Sum iff parts Sum In top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/InternalDirectSumOfParts.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/InternalDirectSumOfParts.lean#L22-L24

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_32.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
open Formalism.BasicNotions
universe u v

theorem GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.partsSum_iff_partsSumIn_top (R : Ranks) {FT : Type u} (M : ℕ → Type v)
    [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)] (part : ∀ j, FT → Submodule ℂ (M j)) :
    PartsSum R M part ↔ PartsSumIn R M (fun _ => ⊤) part := by sorry
