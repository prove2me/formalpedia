-- Prove2me | Theorems.hex_fd.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_line_b8369740d688
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_line_b8369740d688
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:56:00.714044+00:00
-- url     : https://prove2.me/theorems/fd87e7fa-ce53-4242-8eea-1d213f8e286f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb deriv line b8369740d688: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb deriv line b8369740d688
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb deriv line b8369740d688 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb deriv line b8369740d688 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviHolPerturb.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviHolPerturb.lean#L38-L44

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_line_b8369740d688 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (J → ℂ) → F} {z : J → ℂ}
    (hf : DifferentiableAt ℝ f z) (e : J → ℂ) :
    deriv (fun s : ℝ => f (z + s • e)) 0 = fderiv ℝ f z e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviHolPerturb».«deriv_line» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_line_b8369740d688
