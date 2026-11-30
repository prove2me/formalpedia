-- Prove2me | Theorems.hex_ec.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_norm_power_product_lower_bound
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.norm_power_product_lower_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:55:49.769443+00:00
-- url     : https://prove2.me/theorems/ec035666-6298-5594-8c5d-c0924963355d
-- title:
--   Mult1: norm power product lower bound
-- statement:
--   The Mult1 construction uses the norm power product lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeConvA.lean#L116-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeConvA.lean#L116-L135

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.norm_power_product_lower_bound {a g b : Mat k r} (ha : IsUnit a) (hb : IsUnit b) (hg : g ≠ 0) {A : ℝ} (hA : 0 ≤ A) :
    bcPow A (g : Mt k r) * (bcPow A (a : Mt k r) * bcPow A (b : Mt k r)) ≤ bcPow A ((a * g * b : Mat k r) : Mt k r) := by sorry
