-- Prove2me | Theorems.hex_ea.hex_24.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_squareMean_eq_4e7207461a9c
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_squareMean_eq_4e7207461a9c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:12:31.615748+00:00
-- url     : https://prove2.me/theorems/ea244afe-6c42-5698-bdf7-629e6662c4c5
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form square Mean eq 4e7207461a9c: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form square Mean eq 4e72
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form square Mean eq 4e7207461a9c construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form square Mean eq 4e7207461a9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L115-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L115-L124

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_squareMean_eq_4e7207461a9c (g : MvPolynomial (Fin 2) ℝ) :
    squareMean g = ∑ d ∈ g.support,
      g.coeff d * (uniformMean (fun t : ℝ => t ^ d 0) * uniformMean (fun t : ℝ => t ^ d 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«squareMean_eq» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_squareMean_eq_4e7207461a9c
