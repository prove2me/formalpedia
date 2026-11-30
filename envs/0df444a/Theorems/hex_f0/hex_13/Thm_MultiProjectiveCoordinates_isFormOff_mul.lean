-- Prove2me | Theorems.hex_f0.hex_13.Thm_MultiProjectiveCoordinates_isFormOff_mul
-- name    : MultiProjectiveCoordinates.isFormOff_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:27:32.137339+00:00
-- url     : https://prove2.me/theorems/f0133231-a2b6-4653-8a83-1b2a24de3f33
-- title:
--   Multi Projective Coordinates: is Form Off mul
-- statement:
--   The Multi Projective Coordinates construction uses the is Form Off mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/IsFormOffMul.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/IsFormOffMul.lean#L7-L12

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_24.hex_91.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_AevalCoordProd
import Definitions.hex_dc.hex_a7.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_IsFormOffMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology

theorem MultiProjectiveCoordinates.isFormOff_mul : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (d : ℕ) (u v : MRing ι), IsArithVar (mCoordIdeal y) d → IsFormOff (mCoordIdeal y) u → IsFormOff (mCoordIdeal y) v → IsFormOff (mCoordIdeal y) (u * v) := by sorry
