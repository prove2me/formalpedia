-- Prove2me | Theorems.hex_ec.hex_0a.Thm_ReciprocityTheory_ChartRestriction_L1_trans_derivative_map
-- name    : ReciprocityTheory.ChartRestriction.L1.trans_derivative_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:24:48.852182+00:00
-- url     : https://prove2.me/theorems/ec0ae1e5-3c30-5d37-ab66-52323fba63dd
-- title:
--   L1: trans derivative map
-- statement:
--   The L1 construction uses the trans derivative map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnTrans.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnTrans.lean#L89-L92

import Mathlib
import Definitions.hex_fa.hex_90.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnWp
import Definitions.hex_29.hex_06.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnTrans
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

theorem ReciprocityTheory.ChartRestriction.L1.trans_derivative_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : R⟦X⟧) :
    derivative S (PowerSeries.map φ f) = PowerSeries.map φ (derivative R f) := by sorry
