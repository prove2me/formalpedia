-- Prove2me | Theorems.hex_db.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_term_eq_979a1c7d871d
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_term_eq_979a1c7d871d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:31.039128+00:00
-- url     : https://prove2.me/theorems/dbe723c8-2442-49fc-a0fc-becf26905822
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form term eq 979a1c7d871d: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form term eq 979a1c7d871d
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form term eq 979a1c7d871d construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form term eq 979a1c7d871d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L60-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L60-L71

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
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
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_term_eq_979a1c7d871d (h0 : ZonalBilinearFormula.Statement) (a b : ℕ) :
    ∫ p, kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ * (height p.1 ^ a * height p.2 ^ b) ∂pairMeasure =
      -(1 / 2) * uniformMean (fun t : ℝ => t ^ a) * uniformMean (fun t : ℝ => t ^ b) -
        (1 / 4) * ∫ c in (-1 : ℝ)..1,
          centredPrimitive (Polynomial.X ^ a) c * centredPrimitive (Polynomial.X ^ b) c /
            (1 - c ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«term_eq» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_term_eq_979a1c7d871d
