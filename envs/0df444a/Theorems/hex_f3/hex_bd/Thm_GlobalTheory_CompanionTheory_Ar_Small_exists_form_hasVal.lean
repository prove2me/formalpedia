-- Prove2me | Theorems.hex_f3.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Small_exists_form_hasVal
-- name    : GlobalTheory.CompanionTheory.Ar.Small.exists_form_hasVal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:34:09.583449+00:00
-- url     : https://prove2.me/theorems/f3bd5c6a-10ce-51b2-853b-d3edd4867a6a
-- title:
--   Small: exists form has Val
-- statement:
--   The Small construction uses the exists form has Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsFormDefiningValue.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsFormDefiningValue.lean#L9-L10

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_3a.hex_31.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_ExistsFormWithValuation
import Definitions.hex_98.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFormDefiningValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small

theorem GlobalTheory.CompanionTheory.Ar.Small.exists_form_hasVal : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω), Birational y → IsRelevant (mCoordIdeal y) → ∀ (a : K → ℤ) (s : Ω), ∃ h : MRing ι, IsFormOff (mCoordIdeal y) h ∧ ∀ (𝕜 : Type) [Field 𝕜] (z : (Σ k, ι k) → 𝕜), aeval z h ≠ 0 → ∃ w, HasVal y a s z w := by sorry
