-- Prove2me | Theorems.hex_ec.hex_d3.Thm_ReciprocityTheory_ChartRestriction_L1_shortW_map
-- name    : ReciprocityTheory.ChartRestriction.L1.shortW_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:25:31.282072+00:00
-- url     : https://prove2.me/theorems/ecd30147-9afe-471f-85ca-c0e6986b4ed9
-- title:
--   L1: short W map
-- statement:
--   The L1 construction uses the short W map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnWp.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnWp.lean#L11-L13

import Mathlib
import Definitions.hex_49.hex_d7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_LatModel
import Definitions.hex_fa.hex_90.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnWp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1

theorem ReciprocityTheory.ChartRestriction.L1.shortW_map (l : ℕ) [Fact l.Prime] (g2 g3 : ℂ) (ι : ℂ ≃+* ℂ_[l]) :
    A.shortW (ι g2) (ι g3) = (A.shortW g2 g3).map (ι : ℂ →+* ℂ_[l]) := by sorry
