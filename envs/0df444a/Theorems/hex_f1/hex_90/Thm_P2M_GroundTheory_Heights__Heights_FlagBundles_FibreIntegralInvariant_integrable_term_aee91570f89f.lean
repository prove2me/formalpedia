-- Prove2me | Theorems.hex_f1.hex_90.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_term_aee91570f89f
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_term_aee91570f89f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:44.151089+00:00
-- url     : https://prove2.me/theorems/f19037d5-c5fd-519a-bbf7-731d56ae24db
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant integrable term aee91570f89f: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant integrable term aee915
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant integrable term aee91570f89f construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant integrable term aee91570f89f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L182-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L182-L188

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory
open scoped InnerProductSpace Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_term_aee91570f89f
    (hint : Integrable (fun p : Sphere2 × Sphere2 => kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ)
      pairMeasure) (f : Sphere2 × Sphere2 → ℝ) (hf : Continuous f) :
    Integrable (fun p => kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ * f p) pairMeasure := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«integrable_term» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_term_aee91570f89f
