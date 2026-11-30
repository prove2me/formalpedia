-- Prove2me | Theorems.hex_fc.hex_7d.Thm_ReciprocityTheory_L2DbarEstimates_Norm_eval_line
-- name    : ReciprocityTheory.L2DbarEstimates.Norm.eval_line
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T10:59:18.24513+00:00
-- url     : https://prove2.me/theorems/fc7de323-3b17-5509-8e68-288bcfd22159
-- title:
--   Norm: eval line
-- statement:
--   The Norm construction uses the eval line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/SymmetricSections/LineFinite.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/SymmetricSections/LineFinite.lean#L9-L22

import Definitions.hex_99.hex_15.Def_ReciprocityTheory_L2DbarEstimates_SymmetricSections_HoloSectionStatement
import Definitions.hex_13.hex_80.Def_ReciprocityTheory_L2DbarEstimates_SymmetricSections_LineFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Norm
open Filter Topology Asymptotics
universe u

theorem ReciprocityTheory.L2DbarEstimates.Norm.eval_line (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (w : V n) (t : ℂ) :
    (MvPolynomial.aeval (fun i => Polynomial.C (w i) * Polynomial.X) Δ).eval t =
      polyAt n Δ (t • w) := by sorry
