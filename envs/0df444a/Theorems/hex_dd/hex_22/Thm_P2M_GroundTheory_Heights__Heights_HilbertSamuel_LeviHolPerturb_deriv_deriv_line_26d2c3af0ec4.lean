-- Prove2me | Theorems.hex_dd.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_deriv_line_26d2c3af0ec4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_deriv_line_26d2c3af0ec4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:56:03.738767+00:00
-- url     : https://prove2.me/theorems/dd229602-2393-5692-b009-973976e9f98f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb deriv deriv line 26d2c3af0ec4: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb deriv deriv line 26d2c3af0ec4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb deriv deriv line 26d2c3af0ec4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb deriv deriv line 26d2c3af0ec4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviHolPerturb.lean#L46-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviHolPerturb.lean#L46-L68

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_a0.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviHolPerturb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_deriv_line_26d2c3af0ec4 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (J → ℂ) → F}
    {z : J → ℂ} (hf : ContDiffAt ℝ 2 f z) (e : J → ℂ) :
    deriv (deriv fun s : ℝ => f (z + s • e)) 0 = fderiv ℝ (fderiv ℝ f) z e e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviHolPerturb».«deriv_deriv_line» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_deriv_line_26d2c3af0ec4
