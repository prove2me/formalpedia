-- Prove2me | Theorems.hex_fb.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_sg_rk
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA.sg_rk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:44:38.132385+00:00
-- url     : https://prove2.me/theorems/fb77ad6a-4a08-5b66-931b-4b398ce664f4
-- title:
--   Dec A: sg rk
-- statement:
--   The Dec A construction uses the sg rk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean#L47-L48

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA.sg_rk {k r i : ℕ} (h : i < 2 * r + k + 1) : sg k r i = r + k ↔ i = r + k := by sorry
