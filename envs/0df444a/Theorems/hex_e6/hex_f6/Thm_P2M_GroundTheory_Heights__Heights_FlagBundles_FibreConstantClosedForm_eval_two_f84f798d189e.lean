-- Prove2me | Theorems.hex_e6.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_eval_two_f84f798d189e
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_eval_two_f84f798d189e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:22:56.143871+00:00
-- url     : https://prove2.me/theorems/e6f60470-7a90-4abd-8375-b1101f8d1878
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form eval two f84f798d189e: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form eval two f84f798d189e
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form eval two f84f798d189e construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form eval two f84f798d189e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L14-L18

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_eval_two_f84f798d189e (g : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    eval ![x, y] g = ∑ d ∈ g.support, g.coeff d * (x ^ d 0 * y ^ d 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«eval_two» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_eval_two_f84f798d189e
