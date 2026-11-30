-- Prove2me | Theorems.hex_f5.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_Targets_chartRadius_smul_927822f6ab81
-- name    : P2M_GroundTheory_Heights__Heights_Targets_chartRadius_smul_927822f6ab81
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:11:01.014073+00:00
-- url     : https://prove2.me/theorems/f55b3f68-04cc-520d-85d8-06fcfb2e2338
-- title:
--   P2 M Ground Theory Heights  Heights Targets chart Radius smul 927822f6ab81: P2 M Ground Theory Heights  Heights Targets chart Radius smul 927822f6ab81
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets chart Radius smul 927822f6ab81 construction uses the P2 M Ground Theory Heights  Heights Targets chart Radius smul 927822f6ab81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveBoxLattice.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveBoxLattice.lean#L20-L27

import Mathlib
import Definitions.hex_a1.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxLattice
import Definitions.hex_9c.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveFieldNumber
import Definitions.hex_87.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveEmbedOrbit
import Definitions.hex_95.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartLatFull
import Definitions.hex_8c.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNumberFieldBoxCount
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_99.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveBoxLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.Inter
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_chartRadius_smul_927822f6ab81 (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (c : ∀ k, ι k) (d : K → ℂ) (hd : ∀ k, d k ≠ 0)
    (z : (Σ k, ι k) → ℂ) : chartRadius A c (fun p => d p.1 * z p) = chartRadius A c z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«chartRadius_smul» := P2M_GroundTheory_Heights__Heights_Targets_chartRadius_smul_927822f6ab81
