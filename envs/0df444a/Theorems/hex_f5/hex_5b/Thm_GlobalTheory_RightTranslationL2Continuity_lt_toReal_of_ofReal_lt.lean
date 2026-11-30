-- Prove2me | Theorems.hex_f5.hex_5b.Thm_GlobalTheory_RightTranslationL2Continuity_lt_toReal_of_ofReal_lt
-- name    : GlobalTheory.RightTranslationL2Continuity.lt_toReal_of_ofReal_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:01:51.016364+00:00
-- url     : https://prove2.me/theorems/f55b4283-ba31-4ded-b686-7a2e612350d3
-- title:
--   Right Translation L2 Continuity: lt to Real of of Real lt
-- statement:
--   The Right Translation L2 Continuity construction uses the lt to Real of of Real lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainFlowIntegralIdentity.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainFlowIntegralIdentity.lean#L49-L53

import Mathlib
import Definitions.hex_ef.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainFlowIntegralIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.RightTranslationL2Continuity
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]

theorem GlobalTheory.RightTranslationL2Continuity.lt_toReal_of_ofReal_lt {a : ℝ} {b : ℝ≥0∞} (hb : b ≠ ∞) (h : ENNReal.ofReal a < b) :
    a < b.toReal := by sorry
